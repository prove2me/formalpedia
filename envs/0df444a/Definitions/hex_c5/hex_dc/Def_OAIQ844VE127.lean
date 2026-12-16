-- Prove2me | Definitions.hex_c5.hex_dc.Def_OAIQ844VE127
-- name    : OAIQ844VE127
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:38:15.618589+00:00
-- url     : https://prove2.me/theorems/c5dcb2d7-1f14-58ce-8b5d-5084bde7d531
-- title:
--   Definitions bundle OAIQ844VE127 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 601 declarations of OpenAI's Lean: 340 definitions, 2 inductive types or structures, 2 instances and 257 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Geometry.ContactCost`, `OAI.NumberTheory.EffectiveVojta.Geometry.jac`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_237`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.O`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.trim`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightField`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.limitedField`, `OAI.NumberTheory.EffectiveVojta.Transfer.Northcott`, `OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobianBound`, `OAI.NumberTheory.EffectiveVojta.Transfer.gain`, `OAI.NumberTheory.EffectiveVojta.Transfer.penalty`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_0`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_1`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_10`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_100`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_103`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_105`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_106`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_109`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_11`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_112`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_113`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_114`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_115`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_116`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_117`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_119`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_120`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_121`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_122`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_124`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_125`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_128`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_130`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_131`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_132`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_133`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_138`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_139`, `OAI.NumberTheory.Transcendence.Effective.ec23793_2611_1_14` and 302 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_Geometry_GenericPoint`, `EffectiveVojta_Geometry_GenericPointInequality`, `EffectiveVojta_Geometry_HeightCosts`, `EffectiveVojta_Geometry_JacobianInequality`, `EffectiveVojta_Jacobian_WittLengthThreshold`, `EffectiveVojta_ManySortedModel_FixedPlaces`, `EffectiveVojta_ManySortedModel_HeightSubfields`, `EffectiveVojta_ManySortedModel_NumberField`, `EffectiveVojta_ManySortedModel_ValuationSubrings`, `EffectiveVojta_Transfer_JacobianGain`, `EffectiveVojta_Transfer_NumberFieldJacobian`, `Transcendence_Eff_AlgOps`, `Transcendence_Eff_Arithmetic`, `Transcendence_Geo_Log_Family`, `Transcendence_Geo_Log_SNCBundle`, `Transcendence_Geo_Log_StrictSmooth`, `Transcendence_Geo_Log_VB`, `Transcendence_Geo_ModSh_Determinant`, `Transcendence_Geo_ModSh_Exterior`, `Transcendence_Geo_ModSh_ExteriorTop`, `Transcendence_Geo_ModSh_Multi`, `Transcendence_Geo_ModSh_TopAlgebra`, `Transcendence_Geo_ModSh_VB`, `Transcendence_Tensor_Diagonal_GrammarReset`, `Transcendence_Tensor_Diagonal_GrammarStep`, `Transcendence_Tensor_Diagonal_PhaseBOutput`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_PhaseBSlabs`, `Vojta_Geometry_Exceptional_ResolutionIndependence`, `Vojta_Geometry_LineBundle_RationalFunctions`, `Vojta_Geometry_LineBundle_SectionOperations`, `Vojta_Geometry_LineBundle_Volume`, `Vojta_Geometry_Logarithmic_CanonicalBundle`, `Vojta_Geometry_Logarithmic_CanonicalComparison`, `Vojta_Geometry_Logarithmic_Chart`, `Vojta_Geometry_Logarithmic_Cotangent`, `Vojta_Geometry_Logarithmic_DeterminantLine`, `Vojta_Geometry_Logarithmic_Discrepancy`, `Vojta_Geometry_Logarithmic_JacobianScalar`, `Vojta_Geometry_Logarithmic_LocalFormula`, `Vojta_Geometry_Logarithmic_LocalGenerator`, `Vojta_Geometry_Logarithmic_LogCotangent`, `Vojta_Geometry_Logarithmic_Monomial`, `Vojta_Geometry_Logarithmic_SmoothDifferentials`, `Vojta_Geometry_Logarithmic_Volume`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE104`, `OAIQ844VE105`, `OAIQ844VE106`, `OAIQ844VE107` and `OAIQ844VE114` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE146`, `OAIQ844VE147`, `OAIQ844VE150` and `OAIQ844VE163`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructible
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_d0.hex_f9.Def_OAIQ844VE104
import Definitions.hex_ae.hex_6a.Def_OAIQ844VE105
import Definitions.hex_32.hex_fe.Def_OAIQ844VE106
import Definitions.hex_73.hex_29.Def_OAIQ844VE107
import Definitions.hex_bb.hex_51.Def_OAIQ844VE114

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_Family
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relative de Rham complex on families

For a family `A : LogFam S`, `A.diff` gives the relative logarithmic
de Rham complex. We package mainly for diagrams `X : J ⥤ LogFam S`:

* `diffs X`; `forms X : CDGACoeffs (sites X)`, `coeffs X : Coeffs (sites X)`.
* `DMap.formsMap` and `DMap.coeffArrow` over any change of base.
* `constMap X α`: scalar constants given ring map `α : R →+* S.X.𝒪.Sections`.

Reindexing is definitional, though unification across reindexing of the
larger expressions here can cost tens of thousands of heartbeats; we
include lemmas below that may be used instead. Schemes small,
no other hypotheses.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

variable {S T U : LogSch}

namespace LogFam

variable {A : LogFam S} {B : LogFam T}
variable {u : S ⟶ T} {v : T ⟶ U}

lemma Map.allows (f : A.Map B u) : B.diff.Allows A.diff f.hom.log :=
  DiffSh.allows_rel_square (φ := B.π.pl) (φ' := A.π.pl)
    (u := u.pl) (v := f.hom.pl) (by rw [← LogSch.comp_pl, f.w, LogSch.comp_pl])

end LogFam

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Multi
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multilinear operations on sheaves

We define `ModSh.Multi` and `ModSh.Alt` bundling multilinear (resp. alternating)
operations. We also show `Site.G` preserves such operations on pointwise modules;
this enables constructing tensor powers and exterior powers via coactions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {ι : Type*} [Finite ι]

namespace ModSh

open Site (G)

variable {R : RingSh X}

variable {M : ι → ModSh R} {N : ModSh R}

namespace Multi

variable (f : Multi M N)

variable {M' : ι → ModSh R} {N' : ModSh R}

section

variable {D : X.pt → Type*} (d : Sheets D)

omit [Finite ι] in
lemma over_update [DecidableEq ι] (s : ∀ i, (M i).Over d) (i : ι) (y : (M i).Over d)
    (p : X.pt) (x : D p) :
    (fun j ↦ Function.update s i y j p x) =
      Function.update (fun j ↦ s j p x) i (y p x) :=
  funext (Function.apply_update (fun j (z : (M j).Over d) ↦ z p x) s i y)
def «over» : MultilinearMap (R.Over d) (fun i ↦ (M i).Over d) (N.Over d) where
  toFun s := ⟨fun p x ↦ f p (fun i ↦ s i p x),
    fun _ _ h ↦ f.good (fun i ↦ (s i).map h)⟩
  map_update_add' s i y z := by
    ext p x
    simp [over_update, MultilinearMap.map_update_add]
  map_update_smul' s i c y := by
    ext p x
    simp [over_update, MultilinearMap.map_update_smul]

def sections : MultilinearMap R.Sections (fun i ↦ (M i).Sections) N.Sections :=
  f.over _

def sec (U : X.Obj) : MultilinearMap (R.Sec U) (fun i ↦ (M i).Sec U) (N.Sec U) :=
  f.over _

@[simp] lemma over_apply (s : ∀ i, (M i).Over d) (p : X.pt) (x : D p) :
    f.over d s p x = f p (fun i ↦ s i p x) := rfl

@[simp] lemma sections_apply (s : ∀ i, (M i).Sections) (p : X.pt) (x : Unit) :
    f.sections s p x = f p (fun i ↦ s i p x) := rfl

@[simp] lemma sec_apply (U : X.Obj) (s : ∀ i, (M i).Sec U) (p : X.pt) (x : X.ptOver U p) :
    f.sec U s p x = f p (fun i ↦ s i p x) := rfl

end

end Multi

namespace Alt

variable {L : ModSh R}

instance instCoeFunForallAlternatingMapStalkStalk : CoeFun (Alt L N ι) (fun _ ↦ ∀ p, L p [⋀^ι]→ₗ[R p] N p) := ⟨stalk⟩

variable (f : Alt L N ι)

def toMulti : Multi (fun _ : ι ↦ L) N where
  stalk p := (f p).toMultilinearMap
  good := f.good

@[simp] lemma toMulti_stalk (p : X.pt) : f.toMulti p = (f p).toMultilinearMap := rfl

variable {L' : ModSh R} {N' : ModSh R}

def precomp (g : L'.Hom L) : Alt L' N ι where
  stalk p := (f p).compLinearMap (g p)
  good := (f.toMulti.precomp (fun _ ↦ g)).good

def postcomp (g : N.Hom N') : Alt L N' ι where
  stalk p := (g p).compAlternatingMap (f p)
  good := g.good.comp f.good

@[simp] lemma precomp_stalk (g : L'.Hom L) (p : X.pt) :
    f.precomp g p = (f p).compLinearMap (g p) := rfl

@[simp] lemma postcomp_stalk (g : N.Hom N') (p : X.pt) :
    f.postcomp g p = (g p).compAlternatingMap (f p) := rfl

variable {D : X.pt → Type*} (d : Sheets D)

def «over» : L.Over d [⋀^ι]→ₗ[R.Over d] N.Over d where
  toMultilinearMap := f.toMulti.over d
  map_eq_zero_of_eq' s i j h ne := by
    ext p x
    exact (f p).map_eq_zero_of_eq (fun k ↦ s k p x) (by rw [h]) ne

def sections : L.Sections [⋀^ι]→ₗ[R.Sections] N.Sections :=
  f.over _

def sec (U : X.Obj) : L.Sec U [⋀^ι]→ₗ[R.Sec U] N.Sec U :=
  f.over _

@[simp] lemma over_apply (s : ι → L.Over d) (p : X.pt) (x : D p) :
    f.over d s p x = f p (fun i ↦ s i p x) := rfl

@[simp] lemma sections_apply (s : ι → L.Sections) (p : X.pt) (x : Unit) :
    f.sections s p x = f p (fun i ↦ s i p x) := rfl

@[simp] lemma sec_apply (U : X.Obj) (s : ι → L.Sec U) (p : X.pt) (x : X.ptOver U p) :
    f.sec U s p x = f p (fun i ↦ s i p x) := rfl

end Alt

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Exterior
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.Wedge.volume_symm_apply _root_.OAI.NumberTheory.Transcendence.Wedge.volume_wedge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exterior powers of sheaf modules

`M.exterior n` with stalks the exterior powers (`Wedge`); universal
alternating map `M.wedgeSh n`. Also the functor on Homs and ordinary or
relative Maps, and exterior multiplication `M.wedgeMul`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

open Site (G)
open Wedge (wedge)

variable {X : Site} {R : RingSh X}

section

variable (M : ModSh R) (n : ℕ)

namespace Exterior

def delta (p : X.pt) :
    Wedge (R p) n (M p) →ₛₗ[R.coact p] G (fun q ↦ Wedge (R q) n (M q)) p :=
  Wedge.liftComp (M.coact p) (G.mapAlt (fun q ↦ wedge (R q) n))

lemma delta_wedge (p : X.pt) (v : Fin n → M p) :
    delta M n p (wedge (R p) n v) =
      G.map (fun q ↦ wedge (R q) n) ((pi (fun _ : Fin n ↦ M)).coact p v) := by
  rw [delta, Wedge.liftComp_wedge, coact_pi]
  rfl

lemma coaction : G.IsCoaction (fun p ↦ delta M n p) :=
  isCoaction_of_map_span (delta M n) (pi (fun _ : Fin n ↦ M)).sheets
    (fun p ↦ wedge (R p) n) (delta_wedge M n) (fun _ ↦ Wedge.wedge_span ..)

end Exterior

abbrev exterior : ModSh R :=
  ofCoact _ (Exterior.coaction M n)

def wedgeSh : M.Alt (M.exterior n) (Fin n) where
  stalk p := wedge (R p) n
  good := (Sheets.map_iff_coact ..).mpr fun p v ↦ by
    change (M.exterior n).coact p _ = _
    unfold exterior
    rw [coact_ofCoact]
    exact Exterior.delta_wedge M n p v

@[simp] lemma wedgeSh_stalk (p : X.pt) :
    M.wedgeSh n p = wedge (R p) n := rfl

lemma generates_wedge :
    Generates (M.exterior n) (pi (fun _ : Fin n ↦ M)).sheets (fun p ↦ wedge (R p) n) :=
  ⟨(M.wedgeSh n).good, fun _ ↦ Wedge.wedge_span ..⟩

end

variable {M : ModSh R} {N : ModSh R} {n : ℕ}

def Alt.lift (f : M.Alt N (Fin n)) : (M.exterior n).Hom N where
  stalk p := Wedge.lift (f p)
  good := ((M.generates_wedge n).map_iff N _).mpr (by
    simp only [Wedge.lift_wedge]
    exact f.good)

@[simp] lemma Alt.lift_stalk (f : M.Alt N (Fin n)) (p : X.pt) :
    f.lift p = Wedge.lift (f p) := rfl

lemma Alt.lift_wedge (f : M.Alt N (Fin n)) (p : X.pt) (v : Fin n → M p) :
    f.lift p (wedge (R p) n v) = f p v :=
  Wedge.lift_wedge ..

lemma Hom.exterior_ext {f g : (M.exterior n).Hom N}
    (h : ∀ p v, f p (wedge (R p) n v) = g p (wedge (R p) n v)) :
    f = g :=
  Hom.ext (funext fun p ↦ Wedge.ext (h p))

@[simp] lemma Alt.postcomp_lift (f : M.Alt N (Fin n)) :
    (M.wedgeSh n).postcomp f.lift = f := by
  ext p v
  exact f.lift_wedge p v

@[simp] lemma Alt.lift_postcomp (f : (M.exterior n).Hom N) :
    ((M.wedgeSh n).postcomp f).lift = f :=
  Hom.exterior_ext fun _ _ ↦ Alt.lift_wedge ..

def Hom.exterior (f : M.Hom N) (n : ℕ) : (M.exterior n).Hom (N.exterior n) where
  stalk p := Wedge.map n (f p)
  good := ((M.generates_wedge n).map_iff _ _).mpr (by
    simp only [Wedge.map_wedge]
    exact ((N.wedgeSh n).precomp f).good)

@[simp] lemma Hom.exterior_stalk (f : M.Hom N) (p : X.pt) :
    f.exterior n p = Wedge.map n (f p) := rfl

@[simp] lemma Hom.exterior_id :
    (Hom.id M).exterior n = Hom.id (M.exterior n) :=
  Hom.ext (funext fun _ ↦ Wedge.map_id)

def Equiv.exterior (e : M.Equiv N) (n : ℕ) : (M.exterior n).Equiv (N.exterior n) where
  stalk p := Wedge.congr n (e p)
  good := (e.toHom.exterior n).good

@[simp] lemma Equiv.exterior_stalk (e : M.Equiv N) (p : X.pt) :
    e.exterior n p = Wedge.congr n (e p) := rfl

section

variable (M) {a b : ℕ}

def exteriorZero : (M.exterior 0).Equiv R.self where
  stalk p := Wedge.zeroEquiv (R p) (M p)
  good := ((M.generates_wedge 0).map_iff R.self
    (fun p ↦ (Wedge.zeroEquiv (R p) (M p)).toLinearMap)).mpr (by
      simp only [LinearEquiv.coe_coe, Wedge.zeroEquiv_wedge]
      exact fun _ _ _ ↦ R.good_one)

def exteriorOne : (M.exterior 1).Equiv M where
  stalk p := Wedge.oneEquiv (R p) (M p)
  good := ((M.generates_wedge 1).map_iff M
    (fun p ↦ (Wedge.oneEquiv (R p) (M p)).toLinearMap)).mpr (by
      simp only [LinearEquiv.coe_coe, Wedge.oneEquiv_wedge]
      exact fun _ _ h ↦ h 0)

@[simp] lemma exteriorZero_stalk (p : X.pt) : M.exteriorZero p = Wedge.zeroEquiv _ _ := rfl
@[simp] lemma exteriorOne_stalk (p : X.pt) : M.exteriorOne p = Wedge.oneEquiv _ _ := rfl

def wedgeMul (h : a + b = n) : (M.exterior a).Pairing (M.exterior b) (M.exterior n) where
  stalk p := Wedge.mul h
  good := ((M.generates_wedge a).map₂_iff (M.generates_wedge b) _ _).mpr (by
    simp only [Wedge.mul_wedge]
    intro U v w hv hw
    apply (M.wedgeSh n).good
    intro i
    simp only [Function.comp_apply]
    cases Fin.cast h.symm i using Fin.addCases with
    | left j => simpa using hv j
    | right j => simpa using hw j)

@[simp] lemma wedgeMul_stalk (h : a + b = n) (p : X.pt) :
    M.wedgeMul h p = Wedge.mul h := rfl

end

namespace Map

variable {Y : Site} {S : RingSh Y} {A : ModSh S} {f : Geom X Y} {φ : RingSh.Map f S R}

lemma exterior_map_iff (u : ∀ p, Wedge (S (f p)) n (A (f p)) →ₛₗ[φ p] M p) :
    (f.pullSheets (A.exterior n).sheets).Map M.sheets (fun p ↦ u p) ↔
      (ModSh.pi (fun _ : Fin n ↦ f.pullMod A)).sheets.Map M.sheets
        (fun p v ↦ u p (wedge (S (f p)) n v)) := by
  rw [(A.generates_wedge n).map_pull_iff M φ u, sheets_pi, Geom.pull_pi]
  exact Iff.rfl

def exterior (u : Map φ A M) (n : ℕ) : Map φ (A.exterior n) (M.exterior n) where
  stalk p := Wedge.mapₛₗ n (u p)
  good := (exterior_map_iff _).mpr (by
    simp only [Wedge.mapₛₗ_wedge]
    exact fun _ _ h ↦ (M.wedgeSh n).good (fun i ↦ u.good (h i)))

@[simp] lemma exterior_stalk (u : Map φ A M) (p : X.pt) :
    u.exterior n p = Wedge.mapₛₗ n (u p) := rfl

end Map
end OAI.NumberTheory.Transcendence.ModSh
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_TopAlgebra
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regularity and algebraic operations

For ringed spaces, regularity API including testing on generators.
-/

section

namespace OAI.NumberTheory.Transcendence.ModSh

open Filter Topology
open scoped TensorProduct

variable {X : Type} [TopologicalSpace X] {x : X} {U : Set X} {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {ι : Type*} [Finite ι]

lemma regAt_pi_iff {L : ι → ModSh R} {v : (pi L).Raw} :
    (pi L).RegAt x v ↔ ∀ i, (L i).RegAt x (fun y ↦ v y i) := by
  refine ⟨fun h i ↦ (proj L i).regAt h, fun h ↦ ?_⟩
  obtain ⟨V, hs, ho, hx⟩ := mem_nhds_iff.mp (eventually_all.mpr fun i ↦ (h i).eventually)
  exact ⟨⟨V, ho⟩, hx, fun i ↦ Sheets.RegOn.good (fun _ hy ↦ hs hy i)⟩

lemma regAt_pi {L : ι → ModSh R} {s : ∀ i, (L i).Raw} (h : ∀ i, (L i).RegAt x (s i)) :
    (pi L).RegAt x (fun y i ↦ s i y) :=
  regAt_pi_iff.mpr h

variable {s : M.Raw} {t : N.Raw}

lemma Multi.regAt {L : ι → ModSh R} (f : Multi L M) {v : ∀ i, (L i).Raw}
    (hv : ∀ i, (L i).RegAt x (v i)) :
    M.RegAt x (fun y ↦ f y (fun i ↦ v i y)) :=
  f.good.regAt (regAt_pi hv)

lemma Multi.regOn {L : ι → ModSh R} (f : Multi L M) {v : ∀ i, (L i).Raw}
    (hv : ∀ i, (L i).RegOn U (v i)) :
    M.RegOn U (fun y ↦ f y (fun i ↦ v i y)) :=
  fun _ hx ↦ f.regAt fun i ↦ hv i hx

lemma Alt.regAt (f : M.Alt N ι) {v : ι → M.Raw} (hv : ∀ i, M.RegAt x (v i)) :
    N.RegAt x (fun y ↦ f y (fun i ↦ v i y)) :=
  f.toMulti.regAt hv

lemma Alt.regOn (f : M.Alt N ι) {v : ι → M.Raw} (hv : ∀ i, M.RegOn U (v i)) :
    N.RegOn U (fun y ↦ f y (fun i ↦ v i y)) :=
  f.toMulti.regOn hv

end OAI.NumberTheory.Transcendence.ModSh
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_VB
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vector bundles and rank

Building on `ModSh.VB`, we introduce `VBOfRank`; also products, tensor products.
-/

section

namespace OAI.NumberTheory.Transcendence.ModSh

open Filter Topology

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {x : X} {U : Set X}
  {ι κ : Type*} {a b : ℕ}

def VBOfRank (M : ModSh R) (n : ℕ) : Prop :=
  ∀ x : X, M.FreeAt x (Fin n)

lemma FreeAt.reindex (h : M.FreeAt x ι) (e : ι ≃ κ) : M.FreeAt x κ := by
  obtain ⟨U, hx, hU⟩ := h
  exact ⟨U, hx, hU.reindex e⟩

namespace VBOfRank

lemma exists_basis (h : M.VBOfRank a) (x : X) : Nonempty (Module.Basis (Fin a) (R x) (M x)) :=
  (h x).exists_basis

lemma finrank (h : M.VBOfRank a) (x : X) [Nontrivial (R x)] :
    Module.finrank (R x) (M x) = a := by
  obtain ⟨b⟩ := h.exists_basis x
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

end VBOfRank

lemma vbOfRank_of_freeAt [Finite ι] (h : ∀ x, M.FreeAt x ι) (e : Nat.card ι = a) :
    M.VBOfRank a :=
  fun x ↦ (h x).reindex (Finite.equivFinOfCardEq e)

end OAI.NumberTheory.Transcendence.ModSh
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_DeterminantLine
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Determinant line -/

section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}}

/-- A line bundle representing the top exterior power, for a vector bundle
of constant rank. (Arbitrary if the hypothesis isn't met.) -/
def detLine (M : ModSh X.𝒪) : X.Line :=
  Classical.epsilon fun L => ∀ n, M.VBOfRank n →
    Nonempty ((M.exterior n).Equiv L.toMod)

end OAI.NumberTheory.Transcendence.ModSh
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_CanonicalBundle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- Relative Kähler differentials. -/
def cotangent (f : X ⟶ S) : ModSh.{0, 0, 0} X.𝒪 :=
  (DiffSh.rel (LogSch.unitsMap f).log).omega

/-- Relative canonical bundle. Intended hypothesis: smooth of constant
relative dimension. (For example smooth over field with X integral.) -/
def canonical (f : X ⟶ S) : X.Line :=
  (cotangent f).detLine

/-- The line `K_X + D` for a reduced boundary. -/
def logCanonical (f : X ⟶ S) (D : Set X) : X.Line :=
  canonical f * boundaryLine D

/-- Relative logarithmic differentials for the Zariski divisorial log structure.
For use principally with simple normal crossings over a field. -/
def logCotangent (f : X ⟶ S) (D : Set X) : ModSh.{0, 0, 0} X.𝒪 :=
  (DiffSh.rel ((LogSch.divisorial X Dᶜ).toUnits f).log).omega

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_CanonicalComparison
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparisons of canonical bundles (statements)
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

structure CanonicalSpec : Prop where
  canonical_baseChange {X Y S T : Scheme.{0}} {p : Y ⟶ X} {q : T ⟶ S}
      {f : X ⟶ S} {g : Y ⟶ T} [Smooth f] :
    IsPullback p g f q → ConstRdim f →
      (canonical g).Isomorphic (p.lineMap (canonical f))
  canonical_precomp {X Y S : Scheme.{0}} (p : Y ⟶ X) [Etale p]
      {f : X ⟶ S} [Smooth f] :
    ConstRdim f →
      (canonical (p ≫ f)).Isomorphic (p.lineMap (canonical f))
  canonical_comp {X S T : Scheme.{0}} {f : X ⟶ S} {g : S ⟶ T}
      [Smooth f] [Smooth g] :
    ConstRdim f → ConstRdim g →
      (canonical (f ≫ g)).Isomorphic (canonical f * f.lineMap (canonical g))
  canonical_etale {X S : Scheme.{0}} (f : X ⟶ S) [Etale f] :
    (canonical f).Isomorphic 1
  /-- Comparison section invertible wherever p is étale. -/
  discrepancy {k : Type} [Field k] {X Y : Scheme.{0}} (p : Y ⟶ X)
      {f : X ⟶ Sp k} [Smooth f] {D : Set X} :
    NC f D → SNC (p ≫ f) (p ⁻¹' D) →
    ConstRdim f → ConstRdim (p ≫ f) →
    ∃ s : Y.Raw,
      (logCanonical (p ≫ f) (p ⁻¹' D) / p.lineMap (logCanonical f D)).Reg s ∧
      ∀ y, p.EtaleAt y → IsUnit (s y)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Exceptional_ResolutionIndependence
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Independence of resolution

Comparing log canonical bundles (cf. [L] “Comparison on a resolved graph”,
and discussion of the definition of log general type).
For a proper birational morphism of smooth pairs with NC boundary and
reduced total-transform SNC upstairs, the log canonical upstairs differs from
the pullback of log canonical downstairs by an effective exceptional divisor.
Thus in the projective case log bigness is unchanged. Relate arbitrary resolutions
by a common resolution.

Also stability under base change by field extensions.
-/

section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

variable {k K : Type} [Field k] [Field K] {X Y : Scheme.{0}}

namespace CanonicalSpec

variable (canon : CanonicalSpec)
include canon

variable {π : X ⟶ Sp k} {D : Set X}

lemma discrepancy_effExceptional (f : Y ⟶ X)
    [Smooth π] [PreconnectedSpace X] [PreconnectedSpace Y]
    (h : NC π D) (h' : SNC (f ≫ π) (f ⁻¹' D)) :
    EffExceptional f (logCanonical (f ≫ π) (f ⁻¹' D) / f.lineMap (logCanonical π D)) := by
  have := h'.smooth
  obtain ⟨s, hs, hu⟩ := canon.discrepancy f h h' (constRdim _) (constRdim _)
  exact ⟨s, hs, fun y hy ↦ hu y (etaleAt_of_mem_isoLocus hy)⟩

attribute [local instance low] IsProjective.isProper

end CanonicalSpec
end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_SectionOperations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational sections API

Key identities:
* `RegAt.toFn`: the stalk value of a section equals the generic value times `coeff`.
* `regular_iff`: a rational section is regular iff represented on a neighborhood.
* `regular_everywhere_iff`: rational sections regular everywhere are sections.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L M : X.Line} {x : X} {s t : X.Raw} {f g : X.Fn}

lemma coeff_inv (L : X.Line) (x : X) :
    L⁻¹.coeff x = (L.coeff x)⁻¹ := map_inv (coeffHom x) L

lemma regular_one : (1 : X.Line).Regular x f ↔ f ∈ X.fnLocal x := by
  rw [Regular, coeff_one, one_mul]

lemma Regular.mul (hf : L.Regular x f) (hg : M.Regular x g) :
    (L * M).Regular x (f * g) := by
  rw [Regular, coeff_mul, mul_mul_mul_comm]
  exact mul_mem hf hg

lemma RegAt.regular (hs : L.RegAt x s) : L.Regular x (X.atGen s) :=
  ⟨s x, hs.toFn⟩

lemma RegAt.regular_inv (hs : L.RegAt x s) (hu : IsUnit (s x)) :
    L⁻¹.Regular x (X.atGen s)⁻¹ := by
  rw [Regular, coeff_inv, ← mul_inv, ← hs.toFn]
  exact X.toFn_inv_mem hu

lemma RegAt.eq_apply (hs : L.RegAt x s) (ht : L.RegAt x t)
    (h : X.atGen s = X.atGen t) : s x = t x := by
  apply X.toFn_injective x
  rw [hs.toFn, ht.toFn, h]

lemma Reg.eq_of_atGen_eq (hs : L.Reg s) (ht : L.Reg t) (h : X.atGen s = X.atGen t) :
    s = t :=
  funext fun x => (hs x).eq_apply (ht x) h

end OAI.NumberTheory.Transcendence.LineBundle

open OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_RationalFunctions
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bigness and rational functions

We include the bridge to full Iitaka dimension:
`big_iff`: some positive power has a nonzero section, and
the function field is algebraic over the ratio field of sections
(ratios taken among sections of the same power).

Key to the algebraic ⇒ big direction: each non-generic point has
a nonzero section of some power vanishing there. Else the ratio field
would be contained in the local ring and then the latter would be
a field. Now use constructible-compactness to cover the complement
of a nonempty affine by finitely many such vanishing loci.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} [IsIntegral X] {L : X.Line}

lemma eff_iff_atGen :
    Eff L ↔ ∃ s : X.Raw, L.Reg s ∧ X.atGen s ≠ 0 := by
  constructor
  · intro h
    obtain ⟨s, hs, hx⟩ := h.exists_section
    exact ⟨s, hs, (show IsUnit (X.atGen s) from hx).ne_zero⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, genericPoint X, (isUnit_iff_ne_zero (a := X.atGen s)).mpr hx⟩

section

variable [CompactSpace X] [QuasiSeparatedSpace X]

lemma Big.ratio (h : Big L) (f : X.Fn) :
    ∃ (n : ℕ) (s t : X.Raw), (L^n).Reg s ∧ (L^n).Reg t ∧
      X.atGen s ≠ 0 ∧ X.atGen t = f * X.atGen s := by
  obtain ⟨r, hr, he⟩ := X.exists_regAt (x := genericPoint X) f
  obtain ⟨U, hx, hr⟩ := hr.exists_regOn
  obtain ⟨d, _, s, hs, hx, _, hi⟩ := h.exists_unitOpen_le hx
  obtain ⟨n, t, ht, heq, _⟩ := (hs.eventually_extend_func (t := r) (fun x h => hr x (hi h))).exists
  refine ⟨d*n, s^n, t, ?_⟩
  rw [pow_mul, map_pow]
  have nz : IsUnit (X.atGen s) := hs.mem_unitOpen.mp hx
  refine ⟨hs.pow _, ht, pow_ne_zero _ nz.ne_zero, ?_⟩
  rw [mul_comm, ← show X.atGen r = f from he]
  exact heq _ hx

lemma Big.eventually_ratios (h : Big L) (M : X.Line) {S : Set X.Fn} (hS : S.Finite) :
    ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ X.atGen s ≠ 0 ∧
      ∀ f ∈ S, ∃ t : X.Raw, (L^n * M).Reg t ∧ X.atGen t = f * X.atGen s := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    filter_upwards [h.eventually_eff_big M] with n hn
    obtain ⟨s, hs, hx⟩ := eff_iff_atGen.mp hn.1
    exact ⟨s, hs, hx, by simp⟩
  | @insert f S _ _ ih =>
    obtain ⟨d, s₀, t₀, hs₀, ht₀, hx₀, he₀⟩ := h.ratio f
    refine eventually_of_add d ?_
    filter_upwards [ih] with n hn
    obtain ⟨s, hs, hx, h⟩ := hn
    rw [pow_add, mul_assoc]
    refine ⟨_, hs₀.mul hs, by rw [map_mul]; exact mul_ne_zero hx₀ hx, ?_⟩
    rintro g (rfl|hg)
    · exact ⟨_, ht₀.mul hs, by rw [map_mul, he₀, mul_assoc, map_mul]⟩
    · obtain ⟨t, ht, he⟩ := h g hg
      exact ⟨_, hs₀.mul ht, by rw [map_mul, he, map_mul, mul_left_comm]⟩

end

/-- Field of ratios of sections of powers (including the 0th power). -/
def ratioField (L : X.Line) : Subfield X.Fn where
  carrier := {f | ∃ (n : ℕ) (s t : X.Raw), (L^n).Reg s ∧ (L^n).Reg t ∧
    X.atGen s ≠ 0 ∧ X.atGen t = f * X.atGen s}
  zero_mem' := ⟨0, 1, 0, by rw [pow_zero]; exact reg_one _, reg_zero _, by simp⟩
  one_mem' := ⟨0, 1, 1, by rw [pow_zero]; exact ⟨reg_one _, reg_one _, by simp⟩⟩
  neg_mem' := by
    rintro f ⟨n, s, t, hs, ht, hx, he⟩
    exact ⟨n, s, -t, hs, ht.neg, hx, by rw [map_neg, he, neg_mul]⟩
  add_mem' := by
    rintro f g ⟨n, s, t, hs, ht, hx, he⟩ ⟨m, u, v, hu, hv, hx', he'⟩
    refine ⟨n+m, s*u, t*u+s*v, ?_⟩
    rw [pow_add, map_add, map_mul, map_mul, map_mul, he, he']
    exact ⟨hs.mul hu, (ht.mul hu).add (hs.mul hv), mul_ne_zero hx hx', by
      rw [add_mul, mul_assoc, mul_left_comm _ g]⟩
  mul_mem' := by
    rintro f g ⟨n, s, t, hs, ht, hx, he⟩ ⟨m, u, v, hu, hv, hx', he'⟩
    refine ⟨n+m, s*u, t*v, ?_⟩
    rw [pow_add, map_mul, map_mul, he, he']
    exact ⟨hs.mul hu, ht.mul hv, mul_ne_zero hx hx', mul_mul_mul_comm ..⟩
  inv_mem' := by
    intro f h
    by_cases hf : f = 0
    · subst f; rwa [inv_zero]
    obtain ⟨n, s, t, hs, ht, hx, he⟩ := h
    exact ⟨n, t, s, ht, hs, he.symm ▸ mul_ne_zero hf hx, by rw [he, inv_mul_cancel_left₀ hf]⟩

lemma Big.ratioField_eq_top [CompactSpace X] [QuasiSeparatedSpace X]
    (h : Big L) : ratioField L = ⊤ :=
  top_unique fun f _ => h.ratio f

lemma exists_nonunit (halg : Algebra.IsAlgebraic (ratioField L) X.Fn)
    (x : X) (hx : x ≠ genericPoint X) :
    ∃ (n : ℕ) (s : X.Raw), (L^n).Reg s ∧ X.atGen s ≠ 0 ∧ ¬ IsUnit (s x) := by
  by_contra! bad
  have hfield : IsField (X.Os x) := by
    apply @field_of_ratios (X.Os x) X.Fn _ _ (X.instAlgebraOsFn x)
      (X.toFn_injective x) (ratioField L) halg
    rintro f ⟨n, s, t, hs, ht, nz, he⟩
    have r := (ht x).regular.mul ((hs x).regular_inv (bad n s hs nz))
    rw [mul_inv_cancel, regular_one, he, mul_assoc, mul_inv_cancel₀ nz, mul_one] at r
    exact r
  let := hfield.toField
  have eq := Scheme.pt.support_map (X.ptOs x) (X.toFn x)
  rw [Scheme.map_toFn, Scheme.support_ptFn, Scheme.pt.support_ptOs] at eq
  exact hx eq.symm

variable [CompactSpace X] [QuasiSeparatedSpace X]

theorem big_of_isAlgebraic (hq : QEff L)
    (halg : Algebra.IsAlgebraic (ratioField L) X.Fn) : Big L := by
  obtain ⟨U, ha, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  let I := {s : X.Raw // ∃ n : ℕ, (L^n).Reg s ∧ X.atGen s ≠ 0}
  obtain ⟨d, hd, h⟩ := hq
  obtain ⟨u, hu, hux⟩ := eff_iff_atGen.mp h
  have : Nonempty I := ⟨u, d, hu, hux⟩
  let Z := WithConstructibleTopology X
  let w : Z → X := fun z => z.ofTopology
  have bad : IsCompact ((w ⁻¹' U)ᶜ) := by
    apply IsClosed.isCompact
    apply IsOpen.isClosed_compl
    apply WithConstructibleTopology.isOpen_iff.mpr
    exact ha.isCompact.isOpen_constructibleTopology_of_isOpen U.isOpen
  let V (i : I) : Set Z := (w ⁻¹' (X.unitOpen i.val))ᶜ
  have ho : ∀ i, IsOpen (V i) := by
    rintro ⟨s, n, hs, _⟩
    apply WithConstructibleTopology.isOpen_iff.mpr
    change @IsOpen X (constructibleTopology X) (↑(X.unitOpen s) : Set X)ᶜ
    apply IsCompact.isOpen_constructibleTopology_of_isClosed _
      (X.unitOpen s).isOpen.isClosed_compl
    simpa only [compl_compl] using hs.isCompact
  have cover : (w ⁻¹' U)ᶜ ⊆ ⋃ i, V i := by
    intro z hz
    have ne : w z ≠ genericPoint X := fun e => hz (show w z ∈ U from e.symm ▸ hx)
    obtain ⟨n, s, hs, hsx, hs'⟩ := exists_nonunit halg (w z) ne
    apply Set.mem_iUnion.mpr
    exact ⟨⟨s, n, hs, hsx⟩, mt hs.mem_unitOpen.mp hs'⟩
  have dir : Directed (· ⊆ ·) V := by
    rintro ⟨s, n, hs, hsx⟩ ⟨t, m, ht, htx⟩
    refine ⟨⟨s*t, n+m, by rw [pow_add]; exact hs.mul ht, by
      rw [map_mul]; exact mul_ne_zero hsx htx⟩, ?_⟩
    suffices X.unitOpen (s*t) ≤ X.unitOpen s ⊓ X.unitOpen t from
      ⟨fun _ h hh => h (this hh).1, fun _ h hh => h (this hh).2⟩
    exact (X.unitOpen_mul ..).le
  obtain ⟨⟨s, n, hs, hsx⟩, hsU⟩ := bad.elim_directed_cover V ho cover dir
  have le : X.unitOpen s ≤ U := by
    intro x hx
    exact by_contra fun hn => hsU (a := .toTopology _ x) hn hx
  have as : IsAffineOpen (X.unitOpen s) := by
    simpa only [inf_eq_right.mpr le] using hs.isAffineOpen_inf ha
  refine ⟨n+d, by omega, s*u, by rw [pow_add]; exact hs.mul hu,
    ⟨genericPoint X, ?_⟩, by rw [Scheme.unitOpen_mul]; exact hu.isAffineOpen_inf as⟩
  exact (isUnit_iff_ne_zero (a := X.atGen (s*u))).mpr
    (by rw [map_mul]; exact mul_ne_zero hsx hux)

theorem big_iff :
    Big L ↔ QEff L ∧ Algebra.IsAlgebraic (ratioField L) X.Fn := by
  refine ⟨fun h => ⟨h.qEff, ?_⟩, fun h => big_of_isAlgebraic h.1 h.2⟩
  rw [h.ratioField_eq_top]
  exact ⟨fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : Subfield X.Fn))⟩

omit [CompactSpace X] [QuasiSeparatedSpace X] in
lemma not_big_one [Nontrivial X] {K : Type} [Field K]
    (π : X ⟶ Sp K) [IsProper π] : ¬ Big (1 : X.Line) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  intro h
  obtain ⟨x, hx⟩ := exists_ne (genericPoint X)
  obtain ⟨n, s, hs, hsη, hsx⟩ := exists_nonunit (big_iff.mp h).2 x hx
  rw [one_pow] at hs
  obtain ⟨a, ha⟩ := Scheme.RegOn.exists_section (X := X) (U := ⊤)
    (hs.regOn _).scheme
  have hne : a ≠ 0 := fun e => hsη (show s (genericPoint X) = 0 by
    rw [← ha _ trivial, e, map_zero])
  let := (isField_of_universallyClosed K π).toField
  apply hsx
  rw [← ha _ trivial]
  exact (isUnit_iff_ne_zero.mpr hne).map _

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_LocalGenerator
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local generators of the log canonical bundle
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open KaehlerDifferential

/-- Dlog determinant gives a local generator, under a fixed choice of identification
of the generic line with the top exterior power of Kähler differentials. -/
def ChartGeneratorThm : Prop :=
  ∀ {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Sp k} {D : Set X}, SNC π D →
    letI := π.spFn.toAlgebra
    ∃ (n : ℕ) (b : Module.Basis (Fin n) X.Fn Ω[X.Fn⁄k]) (c : X.Fn),
      (∀ x : X, π.rdim x = n) ∧ c ≠ 0 ∧
      ∀ (x : X) (z : Fin n → X.Os x), IsLogChart π D x z →
      ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧
        X.atGen u.val = c * b.det (fun i =>
          (X.toFn x (z i))⁻¹ • KaehlerDifferential.D k X.Fn (X.toFn x (z i)))

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Chart
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local boundary coordinate systems

We find log charts on relative SNC pairs over reduced bases.
Differential independence in all characteristics is built into the definitions.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

variable {f : X ⟶ S} {D : Set X} {x : X} {ι : Type} [Fintype ι]

open Scheme.IdealSheafData
open scoped nonZeroDivisors

open KaehlerDifferential

open Scheme.Hom

open Filter Topology OAI.NumberTheory.Transcendence LineBundle

lemma exists_unit_frame (L : X.Line) {a : X.Os x} (ha : IsUnit a) :
    ∃ u : X.Rawˣ, L.RegAt x u.val ∧ u.val x = a := by
  classical
  obtain ⟨s, hs, rfl⟩ := L.sheets.exists_regAt a
  let t : X.Raw := fun y => if IsUnit (s y) then s y else 1
  have ht : IsUnit t :=
    Pi.isUnit_iff.mpr fun y => by dsimp [t]; split <;> simp_all only [isUnit_one]
  exact ⟨ht.unit, RegAt.congr (L := L) hs ((RegAt.eventually_isUnit hs ha).mono
    fun _ hy => (ite_eq_left hy).symm), ite_eq_left ha⟩

lemma exists_raw_unit [IsIntegral X] {a : X.Os x} (ha : IsUnit a) :
    ∃ u : X.Rawˣ, X.RegAt x u.val ∧ X.atGen u.val = X.toFn x a := by
  obtain ⟨u, hu, rfl⟩ := exists_unit_frame 1 ha
  have hr : X.RegAt x u.val := RegAt.scheme hu
  exact ⟨u, hr, hr.toFn.symm⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_StrictSmooth
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative differentials of a strict smooth morphism

Stalkwise coordinate bases, rank bounds, and spanning by global
differentials on affines.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace LogFam

open Module

variable {S : LogSch} (A : LogFam S) {x : A.X}

/-- A coordinate basis for the strict relative differentials. -/
def strictBasis (s : (A.π.log.stalk x).IsStrict) {ι : Type*} {z : ι → A.X.Os x}
    (c : A.π.hom.Chart x z) : Basis ι (A.X.Os x) (A.diff.stalk x).Omega :=
  c.formal.relBasis s

lemma strictBasis_apply (s : (A.π.log.stalk x).IsStrict) {ι : Type*} {z : ι → A.X.Os x}
    (c : A.π.hom.Chart x z) (i) :
    A.strictBasis s c i = (A.diff.stalk x).dx (z i) :=
  c.formal.relBasis_apply s i

end LogFam
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_VB
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The bundle of relative differentials for a strict smooth morphism -/

section

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry CategoryTheory Topology Filter

variable {S : LogSch} (A : LogFam S)

lemma freeAt_of_strict {x : A.X}
    (h : ∀ᶠ y in 𝓝 x, (A.π.log.stalk y).IsStrict)
    (sm : A.π.hom.SmoothAt x) :
    A.diff.omega.FreeAt x (Fin (A.π.hom.rdim x)) := by
  obtain ⟨z,r,c⟩ := sm.exists_chart_raw
  refine ModSh.freeAt_iff_basis.mpr
    ⟨fun i y => (A.diff.stalk y).dx (z i y), ?_, ?_⟩
  · intro i
    exact A.diff.map_dx.regAt (A.X.regAt_𝒪.mpr (r i))
  · filter_upwards [c.eventually z r, h] with y c h
    exact ⟨A.strictBasis h c, A.strictBasis_apply h c⟩

end OAI.NumberTheory.Transcendence.LogFam
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_ExteriorTop
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exterior powers on ringed spaces

Regularity and vector bundle criteria.
-/

section

namespace OAI.NumberTheory.Transcendence.ModSh

open Wedge (wedge)
open Set

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {x : X} {U : Set X} {n : ℕ}

lemma regAt_wedge (M : ModSh R) {v : Fin n → M.Raw}
    (hv : ∀ i, M.RegAt x (v i)) :
    (M.exterior n).RegAt x (fun y ↦ wedge (R y) n (fun i ↦ v i y)) :=
  (M.wedgeSh n).regAt hv

lemma regOn_wedge (M : ModSh R) {v : Fin n → M.Raw}
    (hv : ∀ i, M.RegOn U (v i)) :
    (M.exterior n).RegOn U (fun y ↦ wedge (R y) n (fun i ↦ v i y)) :=
  (M.wedgeSh n).regOn hv

variable {ι : Type*}

lemma FreeOn.exterior (h : M.FreeOn U ι) (n : ℕ) :
    (M.exterior n).FreeOn U (powersetCard ι n) := by
  let : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  obtain ⟨v, hv, b⟩ := freeOn_iff_basis.mp h
  refine freeOn_iff_basis.mpr ⟨_, fun s ↦ regOn_wedge M
    (fun i ↦ hv (powersetCard.ofFinEmbEquiv.symm s i)), fun y hy ↦ ?_⟩
  obtain ⟨c, hc⟩ := b y hy
  exact ⟨Wedge.basis n c, fun s ↦ by simp [Wedge.basis_apply, Function.comp_def, hc]⟩
lemma FreeAt.exterior (h : M.FreeAt x ι) (n : ℕ) :
    (M.exterior n).FreeAt x (powersetCard ι n) := by
  obtain ⟨U, hu, h⟩ := h
  exact ⟨U, hu, h.exterior n⟩

lemma VBOfRank.exterior {a : ℕ} (h : M.VBOfRank a) (n : ℕ) :
    (M.exterior n).VBOfRank (a.choose n) :=
  vbOfRank_of_freeAt (fun x ↦ (h x).exterior n) (by rw [powersetCard.card, Nat.card_fin])

lemma VBOfRank.exterior_top (h : M.VBOfRank n) : (M.exterior n).VBOfRank 1 := by
  simpa using h.exterior n

end OAI.NumberTheory.Transcendence.ModSh
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_ModSh_Determinant
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.comp_lineMap _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Determinants of short exact sequences

For a short exact sequence of sheaf modules whose first and last terms
have stalkwise bases of sizes `a`, `c` respectively, we give the determinant
isomorphism `ModSh.detExact`. Use compatible bases and determinants of
block triangular matrices to construct and characterize it on stalks,
then deduce it is a sheaf morphism by that characterization.

Also the determinant isomorphism for a sum of lines (in the context of
`LineBundle`), and as a corollary the computation of the isomorphism class
for a module resolved by two sums of lines, or of line bundle powers:
`ModSh.det_quotient_lines`, `ModSh.det_quotient_powers`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open scoped TensorProduct
open Module

namespace Wedge

variable {R : Type*} [CommRing R]
  {A : Type*} [AddCommGroup A] [Module R A]
  {B : Type*} [AddCommGroup B] [Module R B]
  {C : Type*} [AddCommGroup C] [Module R C]
  {a b c : ℕ}
  (i : A →ₗ[R] B) (p : B →ₗ[R] C)

lemma exists_detExact (hi : Function.Injective i)
    (h : Function.Exact i p) (hp : Function.Surjective p)
    (ha : Nonempty (Basis (Fin a) R A)) (hc : Nonempty (Basis (Fin c) R C))
    (hb : a + c = b) :
    ∃ e : Wedge R a A ⊗[R] Wedge R c C ≃ₗ[R] Wedge R b B, ∀ x y,
      e (x ⊗ₜ[R] map c p y) = mul hb (map a i x) y := by
  subst b
  obtain ⟨α⟩ := ha
  obtain ⟨γ⟩ := hc
  obtain ⟨β, hβ⟩ := exists_det_basis i p hi h hp α γ
  refine ⟨TensorProduct.congr (volume α) (volume γ) ≪≫ₗ TensorProduct.lid R R ≪≫ₗ
    (volume β).symm, fun x y ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    TensorProduct.lid_tmul, smul_eq_mul, LinearEquiv.symm_apply_eq]
  refine DFunLike.congr_fun (ext_top α
    (f := (LinearMap.mulRight R (volume γ (map c p y))).comp (volume α).toLinearMap)
    (g := (volume β).toLinearMap.comp (((mul rfl).flip y).comp (map a i))) ?_) x
  let x₀ := wedge R a α
  refine DFunLike.congr_fun (ext (f := (LinearMap.mulLeft R (volume α x₀)).comp
    ((volume γ).toLinearMap.comp (map c p)))
    (g := (volume β).toLinearMap.comp (mul rfl (map a i x₀))) ?_) y
  intro v
  simp [x₀, hβ]

end Wedge

namespace ModSh

section

variable {X : Site} {R : RingSh X} {M : ModSh R}
  {A : X.pt → Type*} {a : Sheets A} {g : ∀ p, A p → M p}

lemma Generates.equiv_iff (h : Generates M a g)
    (N : ModSh R) (u : ∀ p, M p ≃ₗ[R p] N p) :
    M.sheets.Map N.sheets (fun p ↦ u p) ↔ a.Map N.sheets (fun p x ↦ u p (g p x)) :=
  h.map_iff N (fun p ↦ (u p).toLinearMap)

end

section Exact

variable {X : Site} {R : RingSh X}
  {A : ModSh R} {B : ModSh R} {C : ModSh R}
  {a b c : ℕ}
  (i : A.Hom B) (p : B.Hom C)
  (hi : ∀ x, Function.Injective (i x))
  (h : ∀ x, Function.Exact (i x) (p x))
  (hp : ∀ x, Function.Surjective (p x))
  (ha : ∀ x, Nonempty (Basis (Fin a) (R x) (A x)))
  (hc : ∀ x, Nonempty (Basis (Fin c) (R x) (C x)))
  (hb : a + c = b)

include hi h hp ha hc hb

lemma exists_detExact :
    ∃ e : ((A.exterior a).tensor (C.exterior c)).Equiv (B.exterior b), ∀ x s t,
      e x (s ⊗ₜ[R x] Wedge.map c (p x) t) = Wedge.mul hb (Wedge.map a (i x) s) t := by
  choose e he using fun x ↦ Wedge.exists_detExact (i x) (p x)
    (hi x) (h x) (hp x) (ha x) (hc x) hb
  refine ⟨⟨e, ?_⟩, he⟩
  have g : Generates (C.exterior c) (B.exterior c).sheets (fun x ↦ Wedge.map c (p x)) :=
    .of_surjective (p.exterior c).good (fun x ↦ Wedge.map_surjective (hp x))
  apply (((Generates.self (A.exterior a)).tensor g).equiv_iff (B.exterior b) e).mpr
  simp only [he]
  exact fun _ _ hs ↦ (B.wedgeMul hb).good ((i.exterior a).good hs.1) hs.2

/-- Determinant isomorphism associated to a short exact sequence. -/
def detExact : ((A.exterior a).tensor (C.exterior c)).Equiv (B.exterior b) :=
  (exists_detExact i p hi h hp ha hc hb).choose

end Exact

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

/-- Twisting is tensoring with a line bundle. -/
def tensorTwist (M : ModSh R) (L : LineBundle R) :
    (L.toMod.tensor M).Equiv (M.twist L) where
  stalk x := TensorProduct.lid (R x) (M x)
  good := (tensor_map_iff (M := L.toMod) (N := M) (P := M.twist L)
      (fun x ↦ (TensorProduct.lid (R x) (M x)).toLinearMap)).mpr
    (by
      simp only [LinearEquiv.coe_coe, TensorProduct.lid_tmul]
      exact Sheets.map₂_of_regAt fun _ _ _ ↦ LineBundle.RegAt.smul_twist (L := L) (M := M))

@[simp] lemma tensorTwist_stalk (M : ModSh R) (L : LineBundle R) (x : X) :
    M.tensorTwist L x = TensorProduct.lid (R x) (M x) := rfl

end ModSh

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {ι : Type*} [Fintype ι]

namespace LineBundle

variable [DecidableEq ι] {x : X} {U : Set X} {L K : ι → LineBundle R}

lemma regAt_det {A : Matrix ι ι R.Raw}
    (h : ∀ i j, (L i * K j).RegAt x (A i j)) :
    ((∏ i, L i) * (∏ j, K j)).RegAt x A.det := by
  rw [Matrix.det_apply]
  refine regAt_sum fun σ _ ↦ Sheets.RegAt.zsmul ?_ (σ.sign : ℤ)
  rw [← Equiv.prod_comp σ L, ← Finset.prod_mul_distrib]
  exact regAt_prod fun j _ ↦ h _ _

lemma regAt_det_stalk {A : ∀ y : X, Matrix ι ι (R y)}
    (h : ∀ i j, (L i * K j).RegAt x (fun y ↦ A y i j)) :
    ((∏ i, L i) * (∏ j, K j)).RegAt x (fun y ↦ (A y).det) := by
  let M : Matrix ι ι R.Raw := Matrix.of fun i j y ↦ A y i j
  have e : M.det = fun y ↦ (A y).det :=
    funext fun y ↦ (Pi.evalRingHom R y).map_det M
  rw [← e]
  exact regAt_det h

lemma regAt_det_stalk_col {A : ∀ y : X, Matrix ι ι (R y)}
    (h : ∀ i j, (L j).RegAt x (fun y ↦ A y i j)) :
    (∏ j, L j).RegAt x (fun y ↦ (A y).det) := by
  simpa using regAt_det_stalk (L := fun _ ↦ 1) (K := L) (A := A) (x := x)
    (fun i j ↦ by rw [one_mul]; exact h i j)

end LineBundle

namespace ModSh

section

variable (L : ι → LineBundle R) {n : ℕ} (e : ι ≃ Fin n)

lemma volume_pi_wedge (x : X) (v : Fin n → ι → R x) [DecidableEq ι] :
    Wedge.volume ((Pi.basisFun (R x) ι).reindex e) (Wedge.wedge (R x) n v) =
      (Matrix.of fun i j ↦ v (e i) j).det := by
  rw [Wedge.volume_wedge, Basis.det_reindex, Pi.basisFun_det]
  rfl

/-- Determinant of a sum of lines, using a chosen ordering. -/
def detPiLine :
    ((pi fun i ↦ (L i).toMod).exterior n).Equiv (∏ i, L i).toMod where
  stalk x := Wedge.volume ((Pi.basisFun (R x) ι).reindex e)
  good := (((pi fun i ↦ (L i).toMod).generates_wedge n).equiv_iff (∏ i, L i).toMod
    (fun x ↦ Wedge.volume ((Pi.basisFun (R x) ι).reindex e))).mpr (by
      classical
      simp -index only [volume_pi_wedge (R := R) e]
      exact Sheets.map_of_regAt fun _ _ h ↦ LineBundle.regAt_det_stalk_col fun i j ↦
        regAt_pi_iff.mp (regAt_pi_iff.mp h (e i)) j)

@[simp] lemma detPiLine_stalk (x : X) :
    Eq (detPiLine L e x) (Wedge.volume ((Pi.basisFun (R x) ι).reindex e)) := rfl

end

end ModSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_JacobianScalar
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The determinant line and Jacobian scalar

For vector bundles of rank n on a scheme, we identify a line representing
the determinant. We deduce multiplicativity of this line in exact sequences.
After a choice of identification, we have volume functions (regular in
this line), with a simple formula under bundle maps. Their conversion factor
is the Jacobian scalar, regular in the ratio of determinant lines.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

open LineBundle

variable {X Y : Scheme.{0}} {M N P : ModSh X.𝒪}

variable {n : ℕ}

lemma VBOfRank.detLine_spec (h : M.VBOfRank n) :
    Nonempty ((M.exterior n).Equiv M.detLine.toMod) := by
  obtain ⟨L, ⟨e⟩⟩ := exists_lineBundle_iff.mpr (fun x =>
    (h.exterior_top x).reindex (Fintype.equivOfCardEq (β := Unit) (by simp)))
  cases isEmpty_or_nonempty (↥X)
  · rw [show M.detLine = L from LineBundle.ext (fun x => isEmptyElim x)]
    exact ⟨e.symm⟩
  · let x : X := Classical.ofNonempty
    suffices ∀ n, M.VBOfRank n → Nonempty ((M.exterior n).Equiv M.detLine.toMod)
      from this n h
    unfold detLine
    refine Classical.epsilon_spec (p := fun L : X.Line => ∀ n, M.VBOfRank n →
      Nonempty ((M.exterior n).Equiv L.toMod)) ⟨L, ?_⟩
    intro m hm
    have : Nontrivial (X.𝒪.stalk x) := inferInstanceAs (Nontrivial (X.Os x))
    rw [← hm.finrank x, h.finrank x]
    exact ⟨e.symm⟩

def VBOfRank.detEquiv (h : M.VBOfRank n) :
    (M.exterior n).Equiv M.detLine.toMod :=
  h.detLine_spec.some

lemma detLine_zero_rank (h : M.VBOfRank 0) : M.detLine.Isomorphic 1 := by
  rw [isomorphic_iff_equiv, toMod_one]
  exact ⟨h.detEquiv.symm.trans M.exteriorZero⟩

lemma detLine_exact {a b c : ℕ} (u : M.Hom N) (v : N.Hom P)
    (hu : ∀ x, Function.Injective (u x))
    (he : ∀ x, Function.Exact (u x) (v x))
    (hv : ∀ x, Function.Surjective (v x))
    (hM : M.VBOfRank a) (hN : N.VBOfRank b) (hP : P.VBOfRank c) (hr : a + c = b) :
    N.detLine.Isomorphic (M.detLine * P.detLine) := by
  rw [isomorphic_iff_equiv, toMod_mul]
  exact ⟨hN.detEquiv.symm.trans <|
    (detExact u v hu he hv hM.exists_basis hP.exists_basis hr).symm.trans <|
    (hM.detEquiv.tensor hP.detEquiv).trans <|
    tensorTwist _ _⟩

open Module

namespace VBOfRank

variable (h : M.VBOfRank n) {x : X}

abbrev detLinearEquiv (h : M.VBOfRank n) (x : X) :
    Wedge (X.Os x) n (M x) ≃ₗ[X.Os x] X.Os x :=
  h.detEquiv x

def volume (h : M.VBOfRank n) (x : X) :
    M x [⋀^Fin n]→ₗ[X.Os x] X.Os x :=
  (h.detLinearEquiv x).toLinearMap.compAlternatingMap (Wedge.wedge _ n)

lemma regAt_volume {t : Fin n → M.Raw} (ht : ∀ i, M.RegAt x (t i)) :
    M.detLine.RegAt x (fun y => h.volume y (fun i => t i y)) :=
  h.detEquiv.toHom.regAt (M.regAt_wedge ht)

lemma volume_basis (b : Basis (Fin n) (X.Os x) (M x)) (v : Fin n → M x) :
    h.volume x v = h.volume x b * b.det v :=
  DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b (h.volume x)) v

lemma isUnit_volume_basis (b : Basis (Fin n) (X.Os x) (M x)) :
    IsUnit (h.volume x b) := by
  obtain ⟨w, e⟩ := (h.detLinearEquiv x).surjective 1
  refine isUnit_iff_exists_inv'.mpr ⟨Wedge.volume b w, ?_⟩
  change Wedge.volume b w • h.detLinearEquiv x (Wedge.wedge _ n b) = _
  rw [← map_smul, Wedge.volume_smul, e]

lemma exists_os_basis (h : M.VBOfRank n) (x : X) :
    Nonempty (Basis (Fin n) (X.Os x) (M x)) :=
  h.exists_basis x

lemma isUnit_volume_iff (v : Fin n → M x) :
    IsUnit (h.volume x v) ↔ ∃ b : Basis (Fin n) (X.Os x) (M x), ⇑b = v := by
  refine ⟨?_, by rintro ⟨b, rfl⟩; exact h.isUnit_volume_basis b⟩
  obtain ⟨b⟩ := h.exists_os_basis x
  rw [h.volume_basis b, IsUnit.mul_iff, ← b.is_basis_iff_det]
  rintro ⟨_, hi, hs⟩
  exact ⟨Basis.mk hi hs.ge, Basis.coe_mk ..⟩

end VBOfRank

namespace Map

variable {Q : ModSh Y.𝒪} {p : Y ⟶ X}

abbrev stalkOs (u : Map p.map𝒪 M Q) (y : Y) :
    M (p y) →ₛₗ[p.mapOs y] Q y :=
  u y

section

variable {L : X.Line} {K : Y.Line} (u : Map p.map𝒪 L.toMod K.toMod)

def lineScalar (u : Map p.map𝒪 L.toMod K.toMod) : Y.Raw :=
  fun y => (p.map𝒪.isBC_mapLine L).lift u y (1 : Y.Os y)

lemma reg_lineScalar : (K / p.lineMap L).Reg u.lineScalar := by
  rw [div_eq_mul_inv, mul_comm]
  exact fun x => twRegOn_lineCoeff ((p.map𝒪.isBC_mapLine L).lift u) (Set.mem_univ x)

lemma lineScalar_mul_mapOs (y : Y) (a : X.Os (p y)) :
    u.lineScalar y * p.mapOs y a = u.stalkOs y a := by
  rw [mul_comm]
  exact (lineCoeff_apply ((p.map𝒪.isBC_mapLine L).lift u) y _).trans
    ((p.map𝒪.isBC_mapLine L).lift_apply u y a)

end

variable (u : Map p.map𝒪 M Q) (h : M.VBOfRank n) (k : Q.VBOfRank n)

def detMap (u : Map p.map𝒪 M Q) (h : M.VBOfRank n) (k : Q.VBOfRank n) :
    Map p.map𝒪 M.detLine.toMod Q.detLine.toMod :=
  ((u.exterior n).precomp h.detEquiv.symm.toHom).postcomp k.detEquiv.toHom

def jacobian (u : Map p.map𝒪 M Q) (h : M.VBOfRank n) (k : Q.VBOfRank n) :
    Y.Raw :=
  (u.detMap h k).lineScalar

lemma reg_jacobian : (Q.detLine / p.lineMap M.detLine).Reg (u.jacobian h k) :=
  (u.detMap h k).reg_lineScalar

lemma volume_comp (y : Y) (v : Fin n → M (p y)) :
    k.volume y (u.stalkOs y ∘ v) =
      u.jacobian h k y * p.mapOs y (h.volume (p y) v) := by
  rw [jacobian, lineScalar_mul_mapOs]
  apply congrArg (k.detLinearEquiv y)
  change Wedge.wedge _ _ _ = Wedge.mapₛₗ _ (u.stalkOs y)
    ((h.detLinearEquiv (p y)).symm (h.detLinearEquiv (p y) (Wedge.wedge _ _ _)))
  rw [LinearEquiv.symm_apply_apply, Wedge.mapₛₗ_wedge]

lemma isUnit_jacobian_iff (y : Y) :
    IsUnit (u.jacobian h k y) ↔ OAI.NumberTheory.Transcendence.IsBC (p.mapOs y) (u.stalkOs y) := by
  obtain ⟨b⟩ := h.exists_os_basis (p y)
  refine ((and_iff_left ((h.isUnit_volume_basis b).map (p.mapOs y))).symm).trans ?_
  rw [← IsUnit.mul_iff,
    ← u.volume_comp h k, k.isUnit_volume_iff]
  constructor
  · rintro ⟨c, e⟩
    exact OAI.NumberTheory.Transcendence.IsBC.of_basis b c _ (congrFun e.symm)
  · intro hb
    exact ⟨hb.basis b, funext (hb.basis_apply b)⟩

variable {u}

lemma IsBC.vbOfRank (hu : u.IsBC) (h : M.VBOfRank n) : Q.VBOfRank n :=
  fun _ => hu.isPullOn.freeAt Filter.univ_mem (h _)

lemma IsBC.detLine (hu : u.IsBC) (h : M.VBOfRank n) :
    Q.detLine.Isomorphic (p.lineMap M.detLine) := by
  have k := hu.vbOfRank h
  have : IsUnit (u.jacobian h k) :=
    Pi.isUnit_iff.mpr fun y => (u.isUnit_jacobian_iff h k y).mpr (hu y)
  exact Isomorphic.symm ⟨this.unit, principal_mul_eq_iff.mpr (u.reg_jacobian h k)⟩

end Map

lemma VBOfRank.pull (h : M.VBOfRank n) (p : Y ⟶ X) :
    (p.map𝒪.pullMod M).VBOfRank n :=
  (p.map𝒪.isBC_unitMod M).vbOfRank h

lemma VBOfRank.detLine_pull (h : M.VBOfRank n) (p : Y ⟶ X) :
    (p.map𝒪.pullMod M).detLine.Isomorphic (p.lineMap M.detLine) :=
  (p.map𝒪.isBC_unitMod M).detLine h

end OAI.NumberTheory.Transcendence.ModSh
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Cotangent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cotangent bundle -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry.cotangent

variable {X Y S T : Scheme.{0}} {f : X ⟶ S}

open LogSch

def dx (f : X ⟶ S) (x : X) : X.Os x →+ cotangent f x :=
  ((family f).diff.stalk x).dx

lemma dx_rel (f : X ⟶ S) (x : X) (a : S.Os (f x)) :
    dx f x (f.mapOs x a) = 0 :=
  Diff.rel_dx ((unitsMap f).log.stalk x) a

lemma regAt_dx (f : X ⟶ S) {x : X} {s : X.Raw} (h : X.RegAt x s) :
    (cotangent f).RegAt x (fun y => dx f y (s y)) :=
  (family f).diff.map_dx.regAt (X.regAt_𝒪.mpr h)

lemma vb {n : ℕ} [Smooth f] (hf : ∀ x, f.rdim x = n) : (cotangent f).VBOfRank n := by
  intro x
  rw [← hf x]
  exact (family f).freeAt_of_strict (Filter.Eventually.of_forall <| unitsMap_strict f)
    (f.smoothAt x)

variable {x : X} {ι : Type*} {z : ι → X.Os x}

def basis (h : f.Chart x z) : Module.Basis ι (X.Os x) (cotangent f x) :=
  (family f).strictBasis (unitsMap_strict f x) h

lemma basis_apply (h : f.Chart x z) (i) : basis h i = dx f x (z i) :=
  (family f).strictBasis_apply (unitsMap_strict f x) h i

variable {p : Y ⟶ X} {q : T ⟶ S}

section

variable {g : Y ⟶ T}

def mapSquare (w : p ≫ f = g ≫ q) :
    ModSh.Map p.map𝒪 (cotangent f) (cotangent g) :=
  (familyMap w).allows.omegaMap

lemma mapSquare_dx (w : p ≫ f = g ≫ q) (y : Y) (a : X.Os (p y)) :
    (mapSquare w).stalkOs y (dx f (p y) a) = dx g y (p.mapOs y a) :=
  ((familyMap w).allows y).omegaMap_dx a

lemma isBC_of_chart (w : p ≫ f = g ≫ q) {y : Y} {z : ι → X.Os (p y)}
    (hf : f.Chart (p y) z) (hg : g.Chart y (p.mapOs y ∘ z)) :
    IsBC (p.mapOs y) ((mapSquare w).stalkOs y) :=
  IsBC.of_basis (basis hf) (basis hg) _ fun i => by
    rw [basis_apply, basis_apply, mapSquare_dx]; rfl

lemma isBC_mapSquare [Smooth f] (sq : IsPullback p g f q) : (mapSquare sq.w).IsBC := by
  intro y
  obtain ⟨z, h⟩ := (f.smoothAt (p y)).exists_chart
  exact isBC_of_chart _ h (h.baseChange sq)

end

variable {g : Y ⟶ S}

def mapOver (w : p ≫ f = g) : ModSh.Map p.map𝒪 (cotangent f) (cotangent g) :=
  mapSquare (w.trans (Category.comp_id _).symm)

lemma mapOver_dx (w : p ≫ f = g) (y : Y) (a : X.Os (p y)) :
    (mapOver w).stalkOs y (dx f (p y) a) = dx g y (p.mapOs y a) :=
  mapSquare_dx _ _ _

lemma isBC_of_etaleAt [Smooth f] (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) :
    IsBC (p.mapOs y) ((mapOver w).stalkOs y) := by
  obtain ⟨z, h⟩ := (f.smoothAt (p y)).exists_chart
  exact isBC_of_chart _ h (w ▸ h.precomp hp)

lemma isBC_mapOver [Smooth f] [Etale p] (w : p ≫ f = g) : (mapOver w).IsBC :=
  fun y => isBC_of_etaleAt w (p.etaleAt y)

end OAI.NumberTheory.Vojta.Geometry.cotangent
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_SmoothDifferentials
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact sequence of smooth differentials; canonical comparison formulas -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

open Module

variable {X Y S T : Scheme.{0}}

def _root_.OAI.NumberTheory.Transcendence.ModSh.Map.homId {M N : ModSh X.𝒪}
    (u : ModSh.Map (Scheme.Hom.map𝒪 (𝟙 X)) M N) : M.Hom N where
  stalk x :=
    { toFun := u x
      map_add' := map_add _
      map_smul' := fun a b =>
        ((u.stalkOs x).map_smulₛₗ a b).trans
          (congrArg (· • u.stalkOs x b) (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) a)) }
  good := Sheets.map_iff_regAt.mpr fun _ _ h => u.regAt h

namespace cotangent

variable (f : X ⟶ S) (g : S ⟶ T)

def towerLeft :
    (f.map𝒪.pullMod (cotangent g)).Hom (cotangent (f ≫ g)) :=
  (f.map𝒪.isBC_unitMod (cotangent g)).lift (mapOver rfl)

def towerRight : (cotangent (f ≫ g)).Hom (cotangent f) :=
  (mapSquare (Category.id_comp (f ≫ g))).homId

lemma towerRight_dx (x : X) (a : X.Os x) :
    towerRight f g x (dx (f ≫ g) x a) = dx f x a :=
  (mapSquare_dx (Category.id_comp (f ≫ g)) x a).trans
    (congrArg (dx f x) (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) a))

lemma tower_exact [Smooth f] [Smooth g] (x : X) :
    Function.Injective (towerLeft f g x) ∧
    Function.Exact (towerLeft f g x) (towerRight f g x) ∧
    Function.Surjective (towerRight f g x) := by
  obtain ⟨z, h⟩ := (f.smoothAt x).exists_chart
  obtain ⟨t, k⟩ := (g.smoothAt (f x)).exists_chart
  have bc : IsBC (f.mapOs x) ((f.map𝒪.unitMod (cotangent g)).stalkOs x) :=
    f.map𝒪.isBC_unitMod _ _
  refine exact_of_basis (R := X.Os x) (bc.basis (basis k)) (basis h)
    (basis (h.comp k)) (fun i => ?_) (fun i => ?_) (fun j => ?_)
  · rw [bc.basis_apply, basis_apply, basis_apply]
    exact ((f.map𝒪.isBC_unitMod (cotangent g)).lift_apply
      (mapOver (p := f) (f := g) rfl) x _).trans (mapOver_dx rfl _ _)
  · rw [basis_apply, towerRight_dx]
    exact dx_rel f x (t i)
  · rw [basis_apply, basis_apply, towerRight_dx]
    rfl

end cotangent

open cotangent

variable {f : X ⟶ S} [Smooth f]

lemma canonical_baseChange {p : Y ⟶ X} {q : T ⟶ S}
    {g : Y ⟶ T} (sq : IsPullback p g f q) (hf : ConstRdim f) :
    (canonical g).Isomorphic (p.lineMap (canonical f)) :=
  have ⟨_, e⟩ := hf
  (isBC_mapSquare sq).detLine (vb e)

lemma canonical_precomp (p : Y ⟶ X) [Etale p] (hf : ConstRdim f) :
    (canonical (p ≫ f)).Isomorphic (p.lineMap (canonical f)) :=
  have ⟨_, e⟩ := hf
  (isBC_mapOver rfl).detLine (vb e)

lemma canonical_comp {g : S ⟶ T} [Smooth g] (hf : ConstRdim f) (hg : ConstRdim g) :
    (canonical (f ≫ g)).Isomorphic (canonical f * f.lineMap (canonical g)) := by
  obtain ⟨m, e⟩ := hf
  obtain ⟨n, d⟩ := hg
  have t := tower_exact f g
  have e' (x : X) : (f ≫ g).rdim x = n + m := by rw [f.rdim_comp, e, d, add_comm]
  rw [mul_comm]
  exact (ModSh.detLine_exact _ _ (fun x => (t x).1) (fun x => (t x).2.1) (fun x => (t x).2.2)
    ((vb d).pull f) (vb e') (vb e) rfl).trans (((vb d).detLine_pull f).mul (.refl _))

lemma canonical_etale (f : X ⟶ S) [Etale f] : (canonical f).Isomorphic 1 :=
  ModSh.detLine_zero_rank (vb f.rdim_of_etale)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Geo_Log_SNCBundle
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The log bundle for an SNC divisor

If the target prelog is trivial and there is a free chart in
coordinates on the source, the logarithmic differentials have
a basis made of dlog of those coordinates, supplemented by ordinary
dx on complementary coordinates.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter

namespace OAI.NumberTheory.Transcendence

open Module LogSch

namespace LogFam

variable {T : LogSch} (A : LogFam T)
variable {ι κ : Type} [_root_.Finite ι] [_root_.Finite κ]
variable {x : A.X}
variable (ht : T.TrivialAt (A.π.hom x))
variable {z : ι → A.total.M x} {y : κ → A.X.Os x}
variable (hz : (A.log.stalk x).IsFreeChart z)
variable (c : A.π.hom.Chart x (Sum.elim (A.total.α x ∘ z) y))

def freeBasis : Basis (ι ⊕ κ) (A.X.Os x) (A.diff.stalk x).Omega :=
  (A.π.isCoord_free ht hz c).basis (hz.isCancel (A.total.isLog x))

lemma freeBasis_apply (j) :
    A.freeBasis ht hz c j =
      Sum.elim ((A.diff.stalk x).dlog ∘ z) ((A.diff.stalk x).dx ∘ y) j := by
  refine ((A.π.isCoord_free ht hz c).basis_apply (hz.isCancel (A.total.isLog x)) j).trans ?_
  cases j <;> rfl

end LogFam

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Monomial
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Monomials in a log chart

On NC pairs over fields. Using `LogSch.DivisorFacts` we translate a log chart into a
free chart of the divisorial log structure. Hence every germ invertible off
the boundary is associated to a monomial in chart coordinates.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence Prelog LogSch

namespace OAI.NumberTheory.Vojta.Geometry

variable {ι : Type}

variable {X Y : Scheme.{0}} {D : Set X}

abbrev boundaryStalkMap (p : Y ⟶ X) (D : Set X) (y : Y) :
    (boundaryStalk D (p y)).Hom (boundaryStalk (p ⁻¹' D) y) (p.mapOs y) :=
  (divisorialMap p (U := (p ⁻¹' D)ᶜ) (V := Dᶜ) (fun _ h => h)).log.stalk y

open Filter Topology

lemma bijective_boundaryStalkMap (p : Y ⟶ X) [IsOpenImmersion p] (D : Set X) (y : Y) :
    Function.Bijective (boundaryStalkMap p D y).map := by
  constructor
  · rintro ⟨a, _⟩ ⟨b, _⟩ h
    exact Subtype.ext ((p.bijective_mapOs y).injective
      (show p.mapOs y a = p.mapOs y b from congrArg (boundaryStalk _ _).α h))
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := (p.bijective_mapOs y).surjective b
    exact ⟨⟨a, (map_mem_divisorialSub_iff p D y a).mp hb⟩, rfl⟩

variable {k : Type} [Field k] {π : X ⟶ Sp k} {x : X} {z : ι → X.Os x}

lemma boundaryLog_eq_ofDivisors {I : ι → X.IdealSheafData} (hs : π.SNC I)
    (hD : ∀ y, y ∈ D ↔ ∃ i, y ∈ (I i).support) :
    boundaryLog D = (ofDivisors I).log := by
  have e : Dᶜ = {y : X | ∀ i, y ∉ (I i).support} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hD, not_exists]
  rw [boundaryLog, e]
  have := DivisorFacts.assemblyStep
  exact DivisorFacts.equal hs

lemma freeGenerators_labels {I : ι → X.IdealSheafData} (hs : π.SNC I)
    (hD : ∀ y, y ∈ D ↔ ∃ i, y ∈ (I i).support)
    (he : ∀ i, (I i).stalk x = Ideal.span {z i}) :
    FreeGenerators (boundaryStalk D x) z := by
  rw [boundaryStalk, boundaryLog_eq_ofDivisors hs hD]
  let m : ι → (ofDivisors I).M x := fun i => ⟨z i,
    mem_divisorsSub_of_fg I (mem_monomials I i) (hs.fg i) (he i)⟩
  exact ⟨m, free_all (hs.sncAt x) m he, fun _ => rfl⟩

open AffineSpace

lemma CrossingChart.freeGenerators {a : X ⟶ 𝔸(ι; Sp k)}
    (h : CrossingChart π D a Set.univ) (x : X) :
    FreeGenerators (boundaryStalk D x) (fun i => a.rawMap (raw _ i) x) := by
  let e := (Equiv.Set.univ ι).symm
  apply freeGenerators_labels (h.labels.restrict e.injective)
  · exact fun y => (h.supports y).trans e.symm.exists_congr_left
  · exact fun i => stalk_comap_coordIdeal _ i _ _

namespace IsLogChart

variable [Fintype ι]

lemma freeGenerators (h : IsLogChart π D x z) (hD : NC π D) :
    FreeGenerators (boundaryStalk D x) z := by
  obtain ⟨U, hx, a, ha, e⟩ := h.exists_crossingChart hD.isClosed hD.isCartier
  let y : U.toScheme := ⟨x, hx⟩
  apply FreeGenerators.of_bijective (boundaryStalkMap U.ι D y)
    (U.ι.bijective_mapOs y) (bijective_boundaryStalkMap U.ι D y)
  convert ha.freeGenerators y using 1
  all_goals try with_reducible_and_instances rfl
  exact funext fun i => (e i).symm

end IsLogChart

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_LogCotangent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Log cotangent bundle on an SNC pair -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry.logCotangent

open LogSch

variable {X Y S : Scheme.{0}} {x : X} {f : X ⟶ S} {D : Set X}

abbrev α (D : Set X) (x : X) : MonoidAt D x →* X.Os x :=
  (boundaryStalk D x).α

section

variable (f D)

def dx (f : X ⟶ S) (D : Set X) (x : X) : X.Os x →+ logCotangent f D x :=
  ((family f D).diff.stalk x).dx

def dlog (f : X ⟶ S) (D : Set X) (x : X) : MonoidAt D x → logCotangent f D x :=
  ((family f D).diff.stalk x).dlog

lemma dx_α (m : MonoidAt D x) : dx f D x (α D x m) = α D x m • dlog f D x m :=
  ((family f D).diff.stalk x).dx_α m

lemma regAt_dlog {m : (boundaryLog D).Raw} (h : (boundaryLog D).RegAt x m) :
    (logCotangent f D).RegAt x (fun y => dlog f D y (m y)) :=
  (family f D).diff.map_dlog.regAt h

def inclusion (f : X ⟶ S) (D : Set X) :
    ModSh.Map (Scheme.Hom.map𝒪 (𝟙 X)) (cotangent f) (logCotangent f D) :=
  (familyForget f D).allows.omegaMap

lemma inclusion_dx (x : X) (a : X.Os x) :
    (inclusion f D).stalkOs x (cotangent.dx f x a) = dx f D x a :=
  (((familyForget f D).allows x).omegaMap_dx a).trans <|
    congrArg (dx f D x) (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) a)

end

section

variable {p : Y ⟶ X} {g : Y ⟶ S} {E : Set Y}

def mapOver (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) :
    ModSh.Map p.map𝒪 (logCotangent f D) (logCotangent g E) :=
  (familyMap w s).allows.omegaMap

lemma mapOver_dx (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) (a : X.Os (p y)) :
    (mapOver w s).stalkOs y (dx f D (p y) a) = dx g E y (p.mapOs y a) :=
  ((familyMap w s).allows y).omegaMap_dx a

end

variable {k : Type} [Field k] {π : X ⟶ Sp k} {ι : Type} [Fintype ι] {z : ι → X.Os x}

lemma exists_log_raw (h : NC π D) (c : IsLogChart π D x z) :
    ∃ m : ι → (boundaryLog D).Raw, (∀ i, (boundaryLog D).RegAt x (m i)) ∧
      (fun i => α D x (m i x)) = z := by
  obtain ⟨l, _, e⟩ := c.freeGenerators h
  choose m hm he using fun i => (boundaryLog D).exists_regAt (l i)
  exact ⟨m, hm, funext fun i => (congrArg (α D x) (he i)).trans (e i)⟩

lemma exists_basis (h : NC π D) (m : ι → MonoidAt D x)
    (c : IsLogChart π D x (α D x ∘ m)) :
    ∃ b : Module.Basis ι (X.Os x) (logCotangent π D x), ∀ i, b i = dlog π D x (m i) := by
  obtain ⟨l, hl, e⟩ := c.freeGenerators h
  obtain rfl : l = m := funext fun i => Subtype.ext (e i)
  let f := Equiv.sumEmpty ι Empty
  have hz : π.Chart x (Sum.elim (α D x ∘ l) (Empty.elim)) := by
    convert c.chart.reindex f using 1
    all_goals try with_reducible_and_instances rfl
    funext i
    cases i with
    | inl => rfl
    | inr i => cases i
  let b := (family π D).freeBasis (trivialAt_units _ _) hl hz
  exact ⟨b.reindex f, fun i =>
    (Module.Basis.reindex_apply b f i).trans
      ((family π D).freeBasis_apply (trivialAt_units _ _) hl hz _)⟩

lemma vb {n : ℕ} (h : SNC π D) (hn : ∀ x, π.rdim x = n) :
    (logCotangent π D).VBOfRank n := by
  intro x
  obtain ⟨z, c⟩ := h.exists_logChart x (hn x)
  obtain ⟨m, hm, rfl⟩ := exists_log_raw h.nc c
  refine ModSh.freeAt_iff_basis.mpr ⟨_, fun i => regAt_dlog π D (hm i), ?_⟩
  filter_upwards [c.eventually (fun i y => α D y (m i y))
    (fun i => X.regAt_𝒪.mp (PrelogSh.raw_regAt (hm i))) h.nc.isCartier] with y hy
  exact exists_basis h.nc (fun i => m i y) hy

end OAI.NumberTheory.Vojta.Geometry.logCotangent
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Volume
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Volumes of coordinate tuples -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S : Scheme.{0}} {f : X ⟶ S} {p : Y ⟶ X} {g : Y ⟶ S} {n : ℕ}

namespace SmoothN

lemma cot (h : SmoothN f n) : (cotangent f).VBOfRank n :=
  have := h.smooth
  cotangent.vb h.rdim

def volume (h : SmoothN f n) (x : X) (z : Fin n → X.Os x) : X.Os x :=
  h.cot.volume x (cotangent.dx f x ∘ z)

lemma volume_chart (h : SmoothN f n) {x : X} {z : Fin n → X.Os x} (c : f.Chart x z) :
    IsUnit (h.volume x z) :=
  h.cot.isUnit_volume_iff _ |>.mpr ⟨_, funext (cotangent.basis_apply c)⟩

def jacobian (h : SmoothN f n) (k : SmoothN g n) (w : p ≫ f = g) : Y.Raw :=
  (cotangent.mapOver w).jacobian h.cot k.cot

variable (h : SmoothN f n) (k : SmoothN g n)

lemma reg_jacobian (w : p ≫ f = g) :
    (canonical g / p.lineMap (canonical f)).Reg (h.jacobian k w) :=
  (cotangent.mapOver w).reg_jacobian h.cot k.cot

lemma volume_pull (w : p ≫ f = g) (y : Y) (z : Fin n → X.Os (p y)) :
    k.volume y (p.mapOs y ∘ z) = h.jacobian k w y * p.mapOs y (h.volume (p y) z) := by
  rw [volume, volume, jacobian, ← (cotangent.mapOver w).volume_comp]
  exact congrArg (k.cot.volume y) (funext fun i => (cotangent.mapOver_dx w y (z i)).symm)

lemma isUnit_jacobian (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) :
    IsUnit (h.jacobian k w y) :=
  have := h.smooth
  ((cotangent.mapOver w).isUnit_jacobian_iff h.cot k.cot y).mpr (cotangent.isBC_of_etaleAt w hp)

lemma volume_etale (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) (z : Fin n → X.Os (p y)) :
    Associated (p.mapOs y (h.volume (p y) z)) (k.volume y (p.mapOs y ∘ z)) := by
  rw [h.volume_pull k w, mul_comm]
  exact associated_mul_unit_right _ _ (h.isUnit_jacobian k w hp)

end SmoothN

variable {K : Type} [Field K]

namespace SNCN

open logCotangent

variable {f : X ⟶ Sp K} {D : Set X}

lemma logCot (h : SNCN f D n) : (logCotangent f D).VBOfRank n :=
  vb h.snc h.dim.rdim

def volume (h : SNCN f D n) (x : X) (z : Fin n → X.Os x) : X.Os x :=
  h.logCot.volume x (dx f D x ∘ z)

def sectionIncl (h : SNCN f D n) : X.Raw :=
  (inclusion f D).jacobian h.dim.cot h.logCot

variable (h : SNCN f D n)

lemma volume_incl (x : X) (z : Fin n → X.Os x) :
    h.volume x z = h.sectionIncl x * h.dim.volume x z := by
  refine Eq.trans ?_ (((inclusion f D).volume_comp h.dim.cot h.logCot x
    (cotangent.dx f x ∘ z)).trans (congrArg (h.sectionIncl x * ·)
      (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) (h.dim.volume x z))))
  exact congrArg (h.logCot.volume x) (funext fun i => (inclusion_dx f D x (z i)).symm)

lemma volume_dlog (x : X) (m : Fin n → MonoidAt D x) :
    h.volume x (α D x ∘ m) =
      (∏ i, α D x (m i)) * h.logCot.volume x (_root_.OAI.NumberTheory.Vojta.Geometry.logCotangent.dlog f D x ∘ m) :=
  (congrArg (h.logCot.volume x) (funext fun i => dx_α f D (m i))).trans
    ((h.logCot.volume x).map_smul_univ (α D x ∘ m) (_root_.OAI.NumberTheory.Vojta.Geometry.logCotangent.dlog f D x ∘ m))

lemma volume_chart {x : X} {z : Fin n → X.Os x} (c : IsLogChart f D x z) :
    Associated (boundarySection D x) (h.volume x z) := by
  refine (c.associated h.snc.nc.isCartier).trans ?_
  obtain ⟨m, _, e⟩ := c.freeGenerators h.snc.nc
  obtain rfl : z = α D x ∘ m := (funext e).symm
  obtain ⟨b, hb⟩ := exists_basis h.snc.nc m c
  rw [h.volume_dlog]
  exact associated_mul_unit_right _ _ ((h.logCot.isUnit_volume_iff _).mpr ⟨b, funext hb⟩)

lemma associated_sectionIncl (x : X) : Associated (boundarySection D x) (h.sectionIncl x) := by
  obtain ⟨z, c⟩ := h.snc.exists_logChart x (h.dim.rdim x)
  refine (h.volume_chart c).trans ?_
  rw [h.volume_incl]
  exact (associated_mul_unit_right _ _ (h.dim.volume_chart c.chart)).symm

lemma associated_volume (x : X) (z : Fin n → X.Os x) :
    Associated (boundarySection D x * h.dim.volume x z) (h.volume x z) := by
  rw [h.volume_incl]
  exact (h.associated_sectionIncl x).mul_right _

variable {g : Y ⟶ Sp K} {E : Set Y}

lemma volume_pull (k : SNCN g E n) (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ)
    (y : Y) (z : Fin n → X.Os (p y)) :
    k.volume y (p.mapOs y ∘ z) = (mapOver w s).jacobian h.logCot k.logCot y *
      p.mapOs y (h.volume (p y) z) := by
  rw [volume, volume, ← (mapOver w s).volume_comp]
  exact congrArg (k.logCot.volume y) (funext fun i => (mapOver_dx w s y (z i)).symm)

lemma boundary_dvd (h : SNCN f D n) (k : SNCN g E n)
    (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ)
    (y : Y) (z : Fin n → X.Os (p y)) :
    p.mapOs y (boundarySection D (p y)) ∣
      boundarySection E y * k.dim.volume y (p.mapOs y ∘ z) := by
  refine dvd_trans ?_ (k.associated_volume _ _).symm.dvd
  rw [h.volume_pull k w s]
  exact dvd_mul_of_dvd_right (map_dvd _ (dvd_trans (dvd_mul_right _ _)
    (h.associated_volume _ _).dvd)) _

end SNCN

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_Discrepancy
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison section of log canonical lines

For a map p between smooth schemes of equal constant dimension over a
field, with normal crossings boundary D on target and E on source, such
that E contains the inverse image of D, we obtain a section s of

  logCanonical(E) / p* logCanonical(D),

uniquely specified by p*σD · s = σE · J(p), where σ denotes boundary section
and J(p) denotes Jacobian. Indeed p*σD is regular (nonzerodivisor) since E is
a divisor. For divisibility it suffices to see p*σD divides σE · vol(p*z)
for any tuple z from target; check this étale locally, reducing to the SNC
case done in Volume. In the case of exact inverse image, σE divides p*σD,
so s is invertible wherever p is étale.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {D : Set X} {E : Set Y}

lemma boundarySection_comap (p : Y ⟶ X) [Smooth p] (hc : (boundaryIdeal D).IsCartier)
    (y : Y) :
    Associated (p.rawMap (boundarySection D) y) (boundarySection (p ⁻¹' D) y) := by
  have h := (cuts_boundary hc).comap p
  rw [← boundaryIdeal_comap] at h
  have hc' := isCartier_boundaryIdeal_comap p hc
  obtain ⟨u, _, e⟩ := h.exists_iso (cuts_boundary hc') hc'
  rw [← e, Pi.mul_apply]
  exact associated_mul_unit_right _ _ (Pi.isUnit_iff.mp u.isUnit y)

variable {K : Type} [Field K] {f : X ⟶ Sp K} {g : Y ⟶ Sp K} {n : ℕ}

namespace NCN

open CategoryTheory.Limits

lemma volume_dvd (h : NCN f D n) (k : NCN g E n) (w : p ≫ f = g)
    (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) (z : Fin n → X.Raw) :
    p.rawMap (boundarySection D) y ∣ boundarySection E y *
      k.dim.volume y (fun a => p.rawMap (z a) y) := by
  obtain ⟨X', Y', i, j, q, _, _, e, ⟨u, rfl⟩, h', k'⟩ := h.exists_split k p y
  have w' : q ≫ i ≫ f = j ≫ g := by rw [← Category.assoc, ← e, Category.assoc, w]
  have s' : Set.MapsTo q (j ⁻¹' E)ᶜ (i ⁻¹' D)ᶜ := by
    intro v hv
    change (q ≫ i) v ∈ Dᶜ
    rw [← e]
    exact s (x := j v) hv
  have comm (t : X.Raw) : j.mapOs u (p.rawMap t (j u)) =
      q.mapOs u (i.rawMap t (q u)) := by
    have eq : (j ≫ p).rawMap t u = (q ≫ i).rawMap t u := by rw [e]
    rw [Scheme.Hom.comp_rawMap, Scheme.Hom.comp_rawMap] at eq
    exact eq
  apply dvd_of_mapOs_dvd j u
  rw [comm, map_mul]
  refine dvd_trans ((boundarySection_comap i h.nc.isCartier _).map _).dvd ?_
  refine dvd_trans (h'.boundary_dvd k' w' s' _ (fun a => i.rawMap (z a) (q u)))
    (mul_dvd_mul (boundarySection_comap j k.nc.isCartier u).symm.dvd ?_)
  refine dvd_trans ?_ (k.dim.volume_etale k'.dim rfl (j.etaleAt u) _).symm.dvd
  exact dvd_of_eq (congrArg (k'.dim.volume u) (funext fun a => (comm (z a)).symm))

variable (h : NCN f D n) (k : NCN g E n)

lemma jacobian_dvd (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) :
    p.rawMap (boundarySection D) y ∣ boundarySection E y * h.dim.jacobian k.dim w y := by
  obtain ⟨z, c⟩ := h.dim.exists_chart (p y)
  choose t _ e using fun a => X.exists_regAt (z a)
  obtain rfl : z = fun a => t a (p y) := (funext e).symm
  refine dvd_trans ?_ (associated_mul_unit_right _ _
    ((h.dim.volume_chart c).map (p.mapOs y))).symm.dvd
  rw [mul_assoc, ← h.dim.volume_pull k.dim w]
  exact h.volume_dvd k w s y t

open scoped nonZeroDivisors

include h k in
lemma regular_pull (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) :
    p.rawMap (boundarySection D) y ∈ (Y.Os y)⁰ := by
  have := k.dim.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian g
  have hc := (cuts_boundary h.nc.isCartier).comap p
  refine hc.regular (k.nc.isCartier.of_support_le ?_ (fun _ => ⟨_, hc.stalk _⟩)) y
  intro u hu
  rw [mem_support_comap, mem_support_boundaryIdeal h.nc.isClosed] at hu
  rw [mem_support_boundaryIdeal k.nc.isClosed]
  by_contra hn
  exact s hn hu

lemma exists_discrepancy (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) :
    ∃ t : Y.Raw, (logCanonical g E / p.lineMap (logCanonical f D)).Reg t ∧
      p.rawMap (boundarySection D) * t = boundarySection E * h.dim.jacobian k.dim w := by
  choose t e using h.jacobian_dvd k w s
  have eq : p.rawMap (boundarySection D) * t = boundarySection E * h.dim.jacobian k.dim w :=
    funext fun y => (e y).symm
  refine ⟨t, ((cuts_boundary h.nc.isCartier).comap p).reg.div (h.regular_pull k s) ?_, eq⟩
  rw [eq, logCanonical, logCanonical, map_mul, ← div_div, mul_div_cancel,
    mul_comm (canonical g), mul_div_assoc]
  exact (cuts_boundary k.nc.isCartier).reg.mul (h.dim.reg_jacobian k.dim w)

open Scheme.IdealSheafData

include h k in
lemma discrepancy (w : p ≫ f = g) (e : E = p ⁻¹' D) :
    ∃ t : Y.Raw,
      (logCanonical g E / p.lineMap (logCanonical f D)).Reg t ∧
      ∀ y, p.EtaleAt y → IsUnit (t y) := by
  subst E
  obtain ⟨t, ht, eq⟩ := h.exists_discrepancy k w (fun _ h => h)
  refine ⟨t, ht, fun y hp => ?_⟩
  have hle : (boundaryIdeal D).comap p ≤ boundaryIdeal (p ⁻¹' D) :=
    le_boundaryIdeal_iff.mpr fun y hy => (mem_support_comap _ _ _).mpr
      ((mem_support_boundaryIdeal h.nc.isClosed).mpr hy)
  have hc := cuts_boundary k.nc.isCartier
  obtain ⟨u, hu⟩ := (hc.dvd_iff ((cuts_boundary h.nc.isCartier).comap p) y).mpr (stalk_mono hle y)
  have e : u * t y = h.dim.jacobian k.dim w y :=
    (mul_cancel_left_mem_nonZeroDivisors (hc.regular k.nc.isCartier y)).mp (by
      rw [← mul_assoc, ← hu]
      exact congrFun eq y)
  exact (IsUnit.mul_iff.mp (e.symm ▸ h.dim.isUnit_jacobian k.dim w hp)).2

end NCN

lemma NC.discrepancy (p : Y ⟶ X) [Smooth f] [Smooth (p ≫ f)]
    (h : NC f D) (k : NC (p ≫ f) (p ⁻¹' D))
    (hf : ConstRdim f) (hg : ConstRdim (p ≫ f)) :
    ∃ t : Y.Raw,
      (logCanonical (p ≫ f) (p ⁻¹' D) / p.lineMap (logCanonical f D)).Reg t ∧
      ∀ y, p.EtaleAt y → IsUnit (t y) := by
  by_cases he : ∃ y, p.EtaleAt y
  · obtain ⟨y, hy⟩ := he
    obtain ⟨n, e⟩ := hf
    obtain ⟨m, d⟩ := hg
    have hn : SmoothN f n := ⟨inferInstance, e⟩
    obtain ⟨z, c⟩ := hn.exists_chart (p y)
    obtain rfl : m = n := (d y).symm.trans ((c.precomp hy).rdim.trans (by simp))
    exact NCN.discrepancy ⟨h, hn⟩ ⟨k, inferInstance, d⟩ rfl rfl
  · exact ⟨0, LineBundle.reg_zero _, fun y hp => (he ⟨y, hp⟩).elim⟩

theorem canonicalSpec : CanonicalSpec where
  canonical_baseChange := canonical_baseChange
  canonical_precomp p := canonical_precomp p
  canonical_comp := canonical_comp
  canonical_etale := canonical_etale
  discrepancy p := by
    intro f _ D h k
    have := k.smooth
    exact h.discrepancy p k.nc

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_LocalFormula
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dlog local generator formula -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {n : ℕ} {D : Set X} {x : X}

namespace SmoothN

open cotangent KaehlerDifferential

lemma volume_det (h : SmoothN π n) (x : X) :
    letI := (π.spOs x).toAlgebra
    ∃ (b : Module.Basis (Fin n) (X.Os x) Ω[X.Os x⁄k]) (c : X.Os x),
      IsUnit c ∧ ∀ z, h.volume x z = c * b.det (KaehlerDifferential.D k (X.Os x) ∘ z) := by
  let := (π.spOs x).toAlgebra
  have hh (a : k) : dx π x (π.spOs x a) = 0 := by
    have e := π.comp_spCoord (𝟙 _) a
    rw [Category.comp_id] at e
    rw [π.spOs_apply, e, π.rawMap_apply, dx_rel]
  obtain ⟨u, hu⟩ : ∃ u : Ω[X.Os x⁄k] →ₗ[X.Os x] cotangent π x,
      ∀ a, u (KaehlerDifferential.D k (X.Os x) a) = dx π x a :=
    Diff.exists_ofKaehler (B := X.Os x) (A := k) (E := (family π).diff.stalk x) hh
  obtain ⟨z, hz⟩ := h.exists_chart x
  have hc := (Sp.chart_iff.mp hz).2
  rw [π.pt_ptOs_sp, Sp.toRingHom_pt] at hc
  change (algebraMap k (X.Os x)).FormalChart z at hc
  let w := (h.cot.volume x).compLinearMap u
  have he (t) : w (KaehlerDifferential.D k (X.Os x) ∘ t) = h.volume x t :=
    congrArg (h.cot.volume x) (funext fun i => hu (t i))
  refine ⟨hc.basis, w hc.basis, ?_, ?_⟩
  · have : ⇑hc.basis = KaehlerDifferential.D k (X.Os x) ∘ z :=
      funext hc.basis_apply
    rw [this, he]
    exact h.volume_chart hz
  · intro t
    rw [← he]
    exact DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det hc.basis w) _

open Topology Filter LineBundle

lemma frame_log (h : SmoothN π n) (hc : (boundaryIdeal D).IsCartier) (z : Fin n → X.Raw)
    (hz : ∀ i, X.RegAt x (z i)) (c : IsLogChart π D x (fun i => z i x)) :
    ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧ ∀ᶠ y in 𝓝 x,
      (∏ i, z i y) * u.val y = h.volume y (fun i => z i y) * boundarySection D y := by
  let v : X.Raw := fun y => h.volume y (fun i => z i y)
  have hv : (canonical π).RegAt x v :=
    h.cot.regAt_volume fun i => regAt_dx π (hz i)
  obtain ⟨a, ha⟩ := (c.associated hc).symm
  obtain ⟨u, hu, e⟩ := exists_unit_frame (logCanonical π D)
    ((h.volume_chart c.chart).mul a.isUnit)
  have ht : X.RegAt x (∏ i, z i) := (X.regAtSubring x).prod_mem fun _ _ => hz _
  have htu : (logCanonical π D).RegAt x ((∏ i, z i) * u.val) :=
    ht.smul (M := (logCanonical π D).toMod) hu
  refine ⟨u, hu, ?_⟩
  have he : ((∏ i, z i) * u.val) x = (v * boundarySection D) x := by
    rw [Pi.mul_apply, Pi.mul_apply, e, Finset.prod_apply, ← ha, mul_left_comm]
  filter_upwards [Sheets.RegAt.eventuallyEq htu (hv.mul ((cuts_boundary hc).reg x)) he] with y hy
  rw [← Finset.prod_apply]
  exact hy

variable [IsIntegral X]

def genericVolume (h : SmoothN π n) (z : Fin n → X.Fn) : X.Fn :=
  h.volume (genericPoint X) z

lemma genericVolume_det (h : SmoothN π n) :
    letI := π.spFn.toAlgebra
    ∃ (b : Module.Basis (Fin n) X.Fn Ω[X.Fn⁄k]) (c : X.Fn),
      IsUnit c ∧ ∀ z, h.genericVolume z =
        c * b.det (KaehlerDifferential.D k X.Fn ∘ z) :=
  h.volume_det (genericPoint X)

lemma frame_atGen (h : SmoothN π n) (hc : (boundaryIdeal D).IsCartier)
    {z : Fin n → X.Os x} (c : IsLogChart π D x z) :
    ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧
      (∏ i, X.toFn x (z i)) * X.atGen u.val =
        h.genericVolume (X.toFn x ∘ z) * X.atGen (boundarySection D) := by
  choose s hs e using fun i => X.exists_regAt (z i)
  obtain rfl : z = (fun i => s i x) := (funext e).symm
  obtain ⟨u, hu, he⟩ := h.frame_log hc s hs c
  refine ⟨u, hu, ?_⟩
  simp only [Function.comp_def, (hs _).toFn]
  have hg : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  exact (he.filter_mono hg).self_of_nhds

end SmoothN

theorem chartGeneratorThm : ChartGeneratorThm := by
  intro k _ X _ π D h
  let := π.spFn.toAlgebra
  have := h.smooth
  obtain ⟨n, e⟩ := constRdim π
  have hn : SmoothN π n := ⟨h.smooth, e⟩
  obtain ⟨b, c, hc, hb⟩ := hn.genericVolume_det
  have hd : X.atGen (boundarySection D) ≠ 0 :=
    nonZeroDivisors.ne_zero ((cuts_boundary h.isCartier).regular h.isCartier (genericPoint X))
  refine ⟨n, b, _, e, mul_ne_zero hd hc.ne_zero, ?_⟩
  intro x z hz
  obtain ⟨u, hu, he⟩ := hn.frame_atGen h.isCartier hz
  refine ⟨u, hu, ?_⟩
  rw [hb] at he
  rw [b.det.map_smul_univ, Finset.prod_inv_distrib, smul_eq_mul, mul_left_comm,
    eq_inv_mul_iff_mul_eq₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => hz.toFn_ne_zero i)),
    he, mul_comm _ (X.atGen _), ← mul_assoc]
  rfl

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Geometry_GenericPoint
attribute [-instance] _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational functions and logarithmic charts at the generic point

In positive dimension some rational function takes a transcendental
value. Each function is the ratio of sections of a power of a big
line bundle. A resolution provides an atlas of logarithmic charts
and a discrepancy section comparing the two log canonical bundles.
These existence results are used to prove termination.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge

namespace OAI.NumberTheory.EffectiveVojta.Geometry

variable {k F : Type} [Field k] [Field F]
  {X : Scheme.{0}} [IsIntegral X] {x : X.pt F}

lemma exists_transcendental_value (π : X ⟶ Sp k) [IsProper π] [CharZero F]
    (hdim : 0 < topologicalKrullDim X) (hx : x.support = genericPoint X) :
    ∃ a : X.Fn, ¬ IsAlgebraic ℚ (x.evalFn hx a) := by
  by_contra! h
  have : CharZero X.Fn := (x.evalFn hx).charZero
  have : Algebra.IsAlgebraic ℚ X.Fn := by
    let ev := (x.evalFn hx).toRatAlgHom
    exact ⟨fun a => (isAlgebraic_algHom_iff ev ev.injective).mp (h a)⟩
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have := (Vojta.nontrivial_iff_topologicalKrullDim_pos X).mpr hdim
  -- Algebraicity would make even the trivial line big.
  exact not_big_one π (big_of_isAlgebraic qEff_one (Algebra.IsAlgebraic.tower_top (K := ℚ) _))

open Filter in
lemma big_eval_ratio (π : X ⟶ Sp k) [IsProper π]
    (hx : x.support = genericPoint X) {A : X.Line} (hA : Big A) (a : X.Fn) :
    ∃ n : ℕ, 0 < n ∧ ∃ s t : X.Raw, (A ^ n).Reg s ∧ (A ^ n).Reg t ∧
      x.eval s ≠ 0 ∧ x.eval t = x.evalFn hx a * x.eval s := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨n, hn, s, hs, hs', h⟩ := ((eventually_gt_atTop 0).and
    (hA.eventually_ratios 1 (Set.finite_singleton a))).exists
  obtain ⟨t, ht, ht'⟩ := h a rfl
  rw [mul_one] at hs ht
  refine ⟨n, hn, s, t, hs, ht, ?_⟩
  rw [← eval_atGen hx s, ← eval_atGen hx t, ht', map_mul]
  exact ⟨(map_ne_zero _).mpr hs', rfl⟩

lemma lift_birat (hx : x.support = genericPoint X)
    {Y : Scheme.{0}} [IsIntegral Y] {f : Y ⟶ X} (hf : Birat f) :
    ∃ (y : Y.pt F) (hy : y.support = genericPoint Y),
      f.pt y = x ∧ Set.range (y.evalFn hy) ⊆ Set.range (x.evalFn hx) := by
  have := hf.isDominant
  let e := RingEquiv.ofBijective f.mapFn hf.bijective_mapFn
  let i := (x.evalFn hx).comp e.symm.toRingHom
  let y := Y.ptFn.map i
  have hy : y.support = genericPoint Y :=
    (Y.ptFn.support_map i).trans Y.support_ptFn
  refine ⟨y, hy, ?_, ?_⟩
  · have : i.comp f.mapFn = x.evalFn hx :=
      RingHom.ext fun a => congrArg _ (e.symm_apply_apply a)
    unfold y
    rw [Scheme.pt.pt_map, f.pt_ptFn, Scheme.pt.map_map, this, x.map_evalFn]
  · have hi : y.evalFn hy = i := Y.ptFn_map_injective (y.map_evalFn hy)
    rw [hi]
    rintro _ ⟨a, rfl⟩
    exact ⟨_, rfl⟩

variable [NumberField k] {π : X ⟶ Sp k} [IsProper π] {D : Set X}

-- Adapted from OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.bound_snc.
lemma atlas [CharZero X.Fn] (snc : SNC π D) :
    Nonempty (Atlas (logCanonical π D) D) := by
  have := snc.smooth
  have := Vojta.isNoetherian_of_finiteType π
  let := π.spFn.toAlgebra
  obtain ⟨n, d, s, hn, hs, det⟩ := chartGeneratorThm snc
  apply atlas_of_relative n d s hs
  intro c
  obtain ⟨z, hz⟩ := snc.exists_logChart c (hn c)
  obtain ⟨u, hu, he⟩ := det c z hz
  exact ⟨X.toFn c ∘ z, u, hz.toFn_ne_zero, hu, he,
    fun hc i => exists_raw_unit (hz.isUnit_off snc.isClosed hc i)⟩

-- Adapted from OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.bound_nc.
/-- Lift the generic point to a proper scheme with a logarithmic atlas.
The lift introduces no new rational function values and lies outside the
zero locus of the discrepancy section. -/
lemma resolve [Smooth π] (nc : NC π D) (hx : x.support = genericPoint X) :
    ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (f : Y ⟶ X) (_ : IsProper (f ≫ π))
      (y : Y.pt F) (hy : y.support = genericPoint Y),
      f.pt y = x ∧ Set.range (y.evalFn hy) ⊆ Set.range (x.evalFn hx) ∧
      ∃ (_ : CharZero Y.Fn) (_ : Algebra.EssFiniteType ℚ Y.Fn)
        (L : Y.Line) (_ : Atlas L (f ⁻¹' D)) (s : Y.Raw),
        (L / f.lineMap (logCanonical π D)).Reg s ∧ y.eval s ≠ 0 := by
  obtain ⟨Y, f, _, _, hf, snc⟩ := exists_resolves π nc.isClosed
    (Set.nonempty_compl.mp nc.dense_compl.nonempty)
  have := snc.smooth
  have := IsProjective.isProper (f ≫ π)
  have := IsProper.of_comp f π
  obtain ⟨y, hy, he, hr⟩ := lift_birat hx hf
  refine ⟨Y, inferInstance, f, inferInstance, y, hy, he, hr, ?_⟩
  let := (f ≫ π).spFn.toAlgebra
  have h0 : CharZero Y.Fn := charZero_of_injective_ringHom (f ≫ π).spFn.injective
  have := (f ≫ π).essFiniteType_spFn
  obtain ⟨s, hs, hs'⟩ := eff_iff_atGen.mp
    ((canonicalSpec.discrepancy_effExceptional f nc snc).eff hf)
  obtain ⟨T⟩ := atlas snc
  refine ⟨h0, Algebra.EssFiniteType.comp ℚ k Y.Fn, _, T, s, hs, ?_⟩
  rw [← eval_atGen hy s]
  exact (map_ne_zero _).mpr hs'

end OAI.NumberTheory.EffectiveVojta.Geometry
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_NumberField
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Number field arithmetic in a many-sorted model

The number field laws give a step size at each finite place, a
lattice of finitely supported functions with a monotone linear
functional, the product formula and a ramification estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]

variable [M.Basic] [M.NumberFieldTheory K]

/-! ## The vector lattice of costs -/

namespace Cost
variable {M K}

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (M.Cost K) :=
  Function.Injective.isOrderedAddMonoid eval (fun a b => funext (add_apply a b)) le_iff.symm

omit [M.Basic] in
lemma nonneg_iff {a : M.Cost K} : 0 ≤ a ↔ ∀ v, 0 ≤ a v := by
  simp only [le_iff, zero_apply]

end Cost

/-! ## The mean -/

variable {M K}

/-! ## Logarithms -/

namespace Place

variable (v : M.Place K)

lemma isNonarchimedean (h : ¬ v.IsInf) : IsNonarchimedean v.abv :=
  ValueLaws.value_add_max v h

lemma abv_ofNat (h : v.IsInf) (n) : v.abv (M.ofNat n) = M.ofNat n :=
  PrimeLaws.value_ofNat v h n

end Place

lemma logAbs_mul {x y : M.ty K} (hx : x ≠ 0) (hy : y ≠ 0) :
    M.logAbs (x * y) = M.logAbs x + M.logAbs y := by
  ext v
  rw [logAbs_apply, map_mul, M.log_mul (v.abv.pos hx).ne' (v.abv.pos hy).ne',
    Cost.add_apply, logAbs_apply, logAbs_apply]

lemma logAbs_add_le {x y : M.ty K} (h : x + y ≠ 0) :
    M.logAbs (x + y) ≤ (M.logAbs x ⊔ M.logAbs y) + (0 ⊔ M.logAbs (2 : M.ty K)) := by
  refine Cost.le_iff.mpr fun v => ?_
  rw [Cost.add_apply, Cost.sup_apply, Cost.sup_apply, Cost.zero_apply]
  simp only [logAbs_apply]
  have hm : M.log (max (v.abv x) (v.abv y)) ≤ max (M.log (v.abv x)) (M.log (v.abv y)) :=
    max_rec' (fun t => M.log t ≤ _) le_sup_left le_sup_right
  have hpos := v.abv.pos h
  by_cases hv : v.IsInf
  · have hxy : v.abv (x + y) ≤ max (v.abv x) (v.abv y) * 2 :=
      (v.abv.add_le _ _).trans (by rw [mul_two]; exact add_le_add le_sup_left le_sup_right)
    have hmax := pos_of_mul_pos_left (hpos.trans_le hxy) zero_le_two
    have htwo : v.abv 2 = 2 := by simpa using v.abv_ofNat hv 2
    rw [htwo]
    refine (M.log_le_log hpos hxy).trans ?_
    rw [M.log_mul hmax.ne' two_ne_zero]
    exact add_le_add hm le_sup_right
  exact le_add_of_le_of_nonneg
    ((M.log_le_log hpos (v.isNonarchimedean hv _ _)).trans hm) le_sup_left

lemma mean_abs_logAbs (x : M.ty K) : M.mean |M.logAbs x| = 2 * M.height x :=
  HeightLaws.mean_abs_logAbs' x

lemma height_eq_mean (x : M.ty K) : M.height x = M.mean (M.logAbs x ⊔ 0) := by
  apply mul_left_cancel₀ (two_ne_zero' M.R)
  rw [← M.mean_abs_logAbs]
  simpa using congrArg M.mean (two_nsmul_sup_eq_add_add_abs_sub (M.logAbs x) 0).symm

/-! ## Charges -/

lemma hit_apply (x : M.ty K) (v : M.Place K) :
    M.hit x v = if M.logAbs x v = 0 then 0 else v.step :=
  (ChargeLaws.hit_spec x v).elim iteInduction

namespace Place

variable (v : M.Place K)

lemma hit_le_step (x : M.ty K) : M.hit x v ≤ v.step := by
  rw [hit_apply]
  split
  · exact v.step_nonneg
  · exact le_rfl

lemma step_le_logP : v.step ≤ v.logP := by
  rw [← M.ram_add_step v]
  exact le_add_of_nonneg_left (Cost.nonneg_iff.mp M.ram_nonneg v)

lemma logP_nonneg : 0 ≤ v.logP := v.step_nonneg.trans v.step_le_logP

end Place

/-! ## Degree and the internal rationals -/

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_HeightSubfields
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Subfields defined by height

For `H` positive unlimited, we can take all elements with height
`O(H)`, `o(H)`, or `O(1)`, getting subfields by height inequalities.
These are external in general.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable [M.Basic] [M.NumberFieldTheory K] {H : M.R}

/-- Form a subfield by cutting out a growth condition on heights. The
condition needs to hold of 1 and be additive and downward-closed on the
nonnegative cone. -/
def heightField (P : M.R → Prop) (one : P 1)
    (add : ∀ {x y}, P x → P y → P (x + y))
    (mono : ∀ {x y}, P x → 0 ≤ y → y ≤ x → P y) :
    Subfield (M.ty K) where
  carrier := {x | P (M.height x)}
  zero_mem' := mono one (M.height_nonneg _) (by simp)
  one_mem' := mono one (M.height_nonneg _) (by simp)
  neg_mem' := fun {x} hx => mono hx (M.height_nonneg _) (M.height_neg x).le
  inv_mem' := fun x hx => mono hx (M.height_nonneg _) (M.height_inv x).le
  mul_mem' := fun hx hy =>
    mono (add hx hy) (M.height_nonneg _) (M.height_mul_le _ _)
  add_mem' := fun hx hy =>
    mono (add one (add hx hy)) (M.height_nonneg _) <|
      (M.height_add_le _ _).trans <| add_le_add_left (by
        linarith only [M.log_le_sub_one_of_pos zero_lt_two]) _

/-- Height is `O(1)`. -/
def limitedField : Subfield (M.ty K) :=
  M.heightField K Limited Limited.one Limited.add Limited.of_le

lemma limited_height_natCast (n : ℕ) : Limited (M.height (n : M.ty K)) :=
  natCast_mem (M.limitedField K) n

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_FixedPlaces
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed versus moving places

A cost supported on fixed places and bounded (by a standard number) at
each of them has bounded mean. We need no
restriction to bounded degree. The proof uses saturation to get a
finite subcover from bounds by a countable family of costs.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable {M K} [M.Basic] [M.NumberFieldTheory K]

namespace Place

variable (v : M.Place K)

lemma limited_logAbs_natCast (n : ℕ) : Limited (M.logAbs (n : M.ty K) v) := by
  have h : |M.logAbs (n : M.ty K) v| ≤ M.height (n : M.ty K) := by
    rw [← M.ofNat_natCast]; exact PrimeLaws.logAbs_ofNat_le v n
  exact (M.limited_height_natCast K n).of_abs_le (h.trans (le_abs_self _))

lemma logAbs_natCast_of_moving (h : v.Moving) (n : ℕ) : M.logAbs (n : M.ty K) v = 0 := by
  simpa using v.logAbs_ofNat_zero n (h n)

omit [M.NumberFieldTheory K] in
lemma exists_prime (h : ¬ v.Moving) : ∃ n : ℕ, v.prime = n := by
  obtain ⟨n, hn⟩ := not_forall.mp h
  exact M.exists_natCast_of_le (le_of_not_gt hn)

lemma limited_logP (h : ¬ v.Moving) : Limited v.logP := by
  rw [← neg_neg v.logP, ← v.logAbs_prime]
  obtain ⟨n, hn⟩ := v.exists_prime h
  rw [hn, M.ofNat_natCast]
  exact (v.limited_logAbs_natCast n).neg

lemma limited_step (h : ¬ v.Moving) : Limited v.step :=
  (v.limited_logP h).of_le v.step_nonneg v.step_le_logP

lemma large_fixed (h : ¬ v.Moving) :
    ∃ n : ℕ, 1 ≤ 2 * |M.logAbs (n : M.ty K) v| := by
  have h2 : 1 ≤ 2 * M.log 2 := by
    have hb := M.log_le_sub_one_of_pos (inv_pos.mpr zero_lt_two)
    rw [M.log_inv] at hb
    linarith only [hb]
  by_cases hv : v.IsInf
  · refine ⟨2, ?_⟩
    have hv' : v.abv 2 = 2 := by simpa using v.abv_ofNat hv ((2 : ℕ) : M.N)
    rw [Nat.cast_ofNat, M.logAbs_apply, hv']
    exact h2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
  obtain ⟨n, hn⟩ := v.exists_prime h
  refine ⟨n, ?_⟩
  rw [← M.ofNat_natCast, ← hn, v.logAbs_prime, abs_neg, abs_of_nonneg v.logP_nonneg]
  refine h2.trans (mul_le_mul_of_nonneg_left (M.log_le_log zero_lt_two ?_) zero_le_two)
  simpa using M.ofNat_le.mpr (v.two_le_prime hv)

end Place

variable [M.Saturated]

lemma bound_mean_of_cover {ι : Type*} [Countable ι]
    (μ : M.Cost K) (a : ι → M.Cost K)
    (ha : ∀ i, 0 ≤ a i) (hL : ∀ i, Limited (M.mean (a i)))
    (cover : ∀ v, ∃ i, μ v ≤ a i v) :
    ∃ n : ℕ, M.mean μ ≤ n := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ι, ∀ v, ∃ i ∈ s, μ v ≤ a i v := by
    by_contra h
    obtain ⟨v, hv⟩ := M.saturate (fun i v => a i v < μ v)
      (fun i => M.internal_cost_lt _ _) (fun s => by
        obtain ⟨v, hv⟩ := not_forall.mp (not_exists.mp h s)
        exact ⟨v, fun i hi => lt_of_not_ge (fun hle => hv ⟨i, hi, hle⟩)⟩)
    obtain ⟨i, hi⟩ := cover v
    exact (hv i).not_ge hi
  have hle : μ ≤ ∑ i ∈ s, a i := Cost.le_iff.mpr fun v => by
    obtain ⟨i, hi, hμ⟩ := hs v
    exact hμ.trans (Cost.le_iff.mp (Finset.single_le_sum (fun j _ => ha j) hi) v)
  obtain ⟨n, hn⟩ : Limited (M.mean (∑ i ∈ s, a i)) := by
    rw [M.mean_sum]
    exact Limited.sum (fun i _ => hL i)
  exact ⟨n, (M.mean_mono hle).trans ((le_abs_self _).trans hn)⟩

/-- Ignore locally bounded errors on fixed places. A cost which is
bounded above at each place and nonpositive at moving places has a
bounded-above mean. -/
theorem fixedCost (μ : M.Cost K) (h : ∀ v, ∃ n : ℕ, μ v ≤ n)
    (hm : ∀ v, v.Moving → μ v ≤ 0) : ∃ n : ℕ, M.mean μ ≤ n := by
  refine bound_mean_of_cover μ (fun i : ℕ × ℕ => i.1 • |M.logAbs (i.2 : M.ty K)|) ?_ ?_ ?_
  · exact fun _ => nsmul_nonneg (abs_nonneg _) _
  · intro i
    rw [M.mean_nsmul, M.mean_abs_logAbs]
    exact (Limited.natCast _).mul ((Limited.ofNat 2).mul (M.limited_height_natCast _ _))
  · intro v
    by_cases hv : v.Moving
    · exact ⟨(0, 0), by simpa using hm v hv⟩
    obtain ⟨n, hn⟩ := h v
    obtain ⟨m, hlog⟩ := v.large_fixed hv
    refine ⟨(n * 2, m), ?_⟩
    rw [Cost.nsmul_apply, Cost.abs_apply, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    exact hn.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hlog)

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_ValuationSubrings
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Valuation subrings and centers

At a place of residue characteristic larger than every standard integer, the logarithmic
absolute value vanishes on the elements algebraic over ℚ. At the remaining places,
`Place.trim` removes bounded errors by an additive projection. In both cases
the valuation ring `Place.O` contains the algebraic elements, so points on a
proper variety over a number field have centers.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u

-- Use a projection along the convex subspace of limited elements.
lemma exists_trim (R : Type) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (moving : Prop) :
    ∃ t : R →+ R, Monotone t ∧ (moving → ∀ x, t x = x) ∧
      (¬moving → ∀ x, Limited x → t x = 0) ∧ ∀ x, Limited (x - t x) := by
  by_cases m : moving
  · exact ⟨.id _, monotone_id, fun _ _ => rfl, fun h => (h m).elim,
      fun x => by simpa using (Limited.zero (K := R))⟩
  let p : Submodule ℚ R :=
    { carrier := {x | Limited x}
      zero_mem' := Limited.zero
      add_mem' := Limited.add
      smul_mem' := fun c _ hx => by
        rw [Rat.smul_def]
        exact (Limited.ratCast c).mul hx }
  obtain ⟨q, h⟩ := p.exists_isCompl
  let t := (q.projection p h.symm).toAddMonoidHom
  have Hz (x) : Limited x → t x = 0 :=
    (Submodule.projection_apply_eq_zero_iff h.symm).mpr
  have Hd (x) : Limited (x - t x) := Submodule.sub_projection_mem h.symm x
  refine ⟨t, ?_, fun hm => (m hm).elim, fun _ => Hz, Hd⟩
  suffices ∀ x : R, 0 ≤ x → 0 ≤ t x by
    intro a b hab
    rw [← sub_nonneg, ← map_sub]
    exact this _ (sub_nonneg.mpr hab)
  intro x hx
  rcases le_total 0 (t x) with ht | ht
  · exact ht
  · exact (Hz x ((Hd x).of_le hx (by simpa using sub_le_sub_left ht x))).ge

lemma contains_algebraic {K : Type} [Field K] [CharZero K]
    (V : ValuationSubring K) (h : ∀ n : ℕ, (n : K)⁻¹ ∈ V)
    {x : K} (hx : IsAlgebraic ℚ x) : x ∈ V := by
  have hq (q : ℚ) : (q : K) ∈ V := by
    rw [Rat.cast_def, div_eq_mul_inv]
    exact mul_mem (intCast_mem V _) (h _)
  let : Algebra ℚ V := ((Rat.castHom K).codRestrict V hq).toAlgebra
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.isIntegral.tower_top (A := V))
  exact y.property

variable {C : Type u} {M : ManySortedModel C} [M.Basic]
variable {F : Fam C} [∀ c, Field (F c)] [∀ c, NumberField (F c)]

namespace Place

variable (v : M.Place F)

/-- An additive choice of representatives of local log values.
At non-moving places we take them modulo limited elements. -/
def trim : M.R →+ M.R :=
  (exists_trim M.R v.Moving).choose

lemma trim_mono : Monotone v.trim :=
  (exists_trim M.R v.Moving).choose_spec.1

lemma trim_moving (h : v.Moving) (x : M.R) : v.trim x = x :=
  (exists_trim M.R v.Moving).choose_spec.2.1 h x

lemma trim_limited (h : ¬ v.Moving) {x : M.R} (hx : Limited x) : v.trim x = 0 :=
  (exists_trim M.R v.Moving).choose_spec.2.2.1 h x hx

lemma limited_sub_trim (x : M.R) : Limited (x - v.trim x) :=
  (exists_trim M.R v.Moving).choose_spec.2.2.2 x

variable [M.NumberFieldTheory F]

lemma trim_step (h : ¬ v.Moving) : v.trim v.step = 0 :=
  v.trim_limited h (v.limited_step h)

lemma trim_logAbs_nat (n : ℕ) : v.trim (M.logAbs (n : M.ty F) v) = 0 := by
  by_cases h : v.Moving
  · rw [v.logAbs_natCast_of_moving h, map_zero]
  · exact v.trim_limited h (v.limited_logAbs_natCast n)

lemma add {x y : M.ty F}
    (hx : v.trim (M.logAbs x v) ≤ 0) (hy : v.trim (M.logAbs y v) ≤ 0) :
    v.trim (M.logAbs (x + y) v) ≤ 0 := by
  obtain h | h := eq_or_ne (x + y) 0
  · simp [h]
  apply (v.trim_mono (Cost.le_iff.mp (M.logAbs_add_le h) v)).trans
  rw [Cost.add_apply, Cost.sup_apply, Cost.sup_apply, Cost.zero_apply]
  have h2 : v.trim (M.logAbs (2 : M.ty F) v) = 0 := by simpa using v.trim_logAbs_nat 2
  rw [map_add, v.trim_mono.map_max, v.trim_mono.map_max, h2, map_zero, max_self, add_zero]
  exact max_le hx hy

lemma mul {x y : M.ty F}
    (hx : v.trim (M.logAbs x v) ≤ 0) (hy : v.trim (M.logAbs y v) ≤ 0) :
    v.trim (M.logAbs (x * y) v) ≤ 0 := by
  obtain rfl | hx' := eq_or_ne x 0
  · simp
  obtain rfl | hy' := eq_or_ne y 0
  · simp
  rw [M.logAbs_mul hx' hy', Cost.add_apply, map_add]
  exact add_nonpos hx hy

/-- Valuation ring corresponding to trimmed log absolute values.
(The convention is that logs evaluate to zero at zero.) -/
def O : ValuationSubring (M.ty F) where
  carrier := {x | v.trim (M.logAbs x v) ≤ 0}
  zero_mem' := show v.trim (M.logAbs (0 : M.ty F) v) ≤ 0 by simp
  one_mem' := show v.trim (M.logAbs (1 : M.ty F) v) ≤ 0 by simp
  add_mem' := add v
  neg_mem' {x} h := show v.trim (M.logAbs (-x) v) ≤ 0 by rwa [M.logAbs_neg]
  mul_mem' := mul v
  mem_or_inv_mem' x := by
    change v.trim (M.logAbs x v) ≤ 0 ∨ v.trim (M.logAbs x⁻¹ v) ≤ 0
    rw [M.logAbs_inv, Cost.neg_apply, map_neg, neg_nonpos]
    exact le_total ..

lemma mem_O {x : M.ty F} : x ∈ v.O ↔ v.trim (M.logAbs x v) ≤ 0 := Iff.rfl

lemma isUnit_O (x : v.O) :
    IsUnit x ↔ (x : M.ty F) ≠ 0 ∧ v.trim (M.logAbs (x : M.ty F) v) = 0 := by
  rw [Submonoid.isUnit_iff_and, v.mem_O, M.logAbs_inv, Cost.neg_apply, map_neg, neg_nonpos,
    (v.mem_O.mp x.2).ge_iff_eq]

lemma algebraic_mem_O {x : M.ty F} (hx : IsAlgebraic ℚ x) : x ∈ v.O :=
  contains_algebraic v.O (fun n => by
    rw [v.mem_O, M.logAbs_inv, Cost.neg_apply, map_neg, v.trim_logAbs_nat, neg_zero]) hx

end Place

/-- Local trimmed comparison implies comparison of means up to a limited error.
Here we rely on countable saturation via `fixedCost`. -/
lemma mean_trim_le [M.NumberFieldTheory F] [M.Saturated] {μ ν : M.Cost F}
    (h : ∀ v : M.Place F, v.trim (μ v) ≤ v.trim (ν v)) :
    ∃ n : ℕ, M.mean μ ≤ M.mean ν + n := by
  have ht (v : M.Place F) : v.trim ((μ - ν) v) ≤ 0 := by
    rw [Cost.sub_apply, map_sub]
    exact sub_nonpos.mpr (h v)
  have hf (v : M.Place F) : ∃ n : ℕ, (μ - ν) v ≤ n := by
    obtain ⟨n, hn⟩ := v.limited_sub_trim ((μ - ν) v)
    have hn' := sub_le_iff_le_add.mp ((le_abs_self _).trans hn)
    exact ⟨n, hn'.trans (add_le_of_nonpos_right (ht v))⟩
  obtain ⟨n, hn⟩ := M.fixedCost _ hf (fun v hv => by simpa only [v.trim_moving hv] using ht v)
  rw [M.mean_sub] at hn
  exact ⟨n, sub_le_iff_le_add'.mp hn⟩

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Geometry_GenericPointInequality
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height inequality at a generic point

Each local cost records one logarithmic term per place of the internal
number field. At a place above a fixed rational place, `trim` discards
bounded errors. At a moving place it leaves each term unchanged.

`FrameCost` compares local heights with a frame of the line bundle.
`ContactCost` bounds the contribution of places centered in the divisor.
The height and contact tests produce costs satisfying these conditions.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Geometry

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
  {X : Scheme.{0}}

/-- Nonnegative local cost covering each moving place centered in the boundary. -/
structure ContactCost (x : X.pt (M.ty F)) (D : Set X) (c : M.Cost F) : Prop where
  nonneg : 0 ≤ c
  step_le (v : M.Place F) (hv : v.Moving) (z : X.pt v.O)
      (hz : z.map (algebraMap v.O (M.ty F)) = x) (h : z.support ∈ D) :
    v.step ≤ c v

end OAI.NumberTheory.EffectiveVojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Geometry_HeightCosts
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frame prices

If `x` is centered at `z`, then a nonvanishing section regular at `z.support` has
(trimmed) log size at most that of a local frame. This is enough to
identify `Price` for generating tuples. Prices for tensor quotients
follow, as does descent along a proper morphism.
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Geometry
open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
  {X Y : Scheme.{0}} {x : X.pt (M.ty F)} {v : M.Place F}

lemma exists_center {k : Type} [Field k] [NumberField k]
    (π : X ⟶ Sp k) [IsProper π] (x : X.pt (M.ty F)) (v : M.Place F) :
    ∃ z : X.pt v.O, z.map (algebraMap v.O (M.ty F)) = x := by
  let i := (π.pt x).toRingHom
  have hi (a) : i a ∈ v.O :=
    v.algebraic_mem_O (IsAlgebraic.algHom i.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic a))
  obtain ⟨z, -, hz⟩ := (π.existsUnique_val (Sp.pt (i.codRestrict v.O hi)) x (by
    rw [Sp.pt_map]
    exact (Sp.pt_toRingHom _).symm)).exists
  exact ⟨z, hz⟩

lemma eval_unit_ne_zero {K : Type} [Field K] (x : X.pt K) (u : X.Rawˣ) : x.eval u ≠ 0 :=
  (u.isUnit.map x.eval).ne_zero

variable {z : X.pt v.O} {L : X.Line} {s : X.Raw} {u : X.Rawˣ}

lemma trim_eval_unit
    (hz : z.map (algebraMap v.O (M.ty F)) = x)
    (hs : X.RegAt z.support s) (hs' : IsUnit (s z.support)) :
    x.eval s ≠ 0 ∧ v.trim (M.logAbs (x.eval s) v) = 0 := by
  rw [← hz, z.eval_map_of_reg _ _ hs]
  exact (v.isUnit_O _).mp (hs'.map z.evalOs)

open Vojta Vojta.Comparison

end OAI.NumberTheory.EffectiveVojta.Geometry
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_JacobianGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gain

Costs in a many-sorted model. The gain for a finite list of charts is the pointwise
maximum of log absolute value (e.g. of a Jacobian determinant) minus a
penalty for the chart. The penalty charges one value-group step in case
some coordinate has nonzero log absolute value.

By convention log absolute value is zero on zero; in intended applications,
coordinates and determinants are nonzero.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

/-- One-step penalty. -/
def penalty (x : I → M.ty F) : M.Cost F :=
  Finset.univ.fold max 0 fun i => M.hit (x i)

/-- Gain. -/
def gain (J : A → M.ty F) (y : A → I → M.ty F) : M.Cost F :=
  Finset.univ.sup' Finset.univ_nonempty fun a => M.logAbs (J a) - penalty (y a)

section
variable (x : I → M.ty F) (v : M.Place F)

lemma penalty_apply :
    penalty x v = if ∀ i, M.logAbs (x i) v = 0 then 0 else v.step := by
  rw [penalty, Cost.fold_sup_apply, Cost.zero_apply]
  split
  next h =>
    apply le_antisymm
    · exact (Finset.fold_max_le _).2 ⟨le_rfl, fun i _ => by rw [hit_apply, ite_eq_left (h i)]⟩
    · exact (Finset.le_fold_max _).2 (.inl le_rfl)
  next h =>
    apply le_antisymm
    · exact (Finset.fold_max_le _).2 ⟨v.step_nonneg, fun i _ => v.hit_le_step _⟩
    · obtain ⟨i, hi⟩ := not_forall.mp h
      exact (Finset.le_fold_max _).2 (.inr ⟨i, Finset.mem_univ _, by rw [hit_apply, ite_eq_right hi]⟩)

lemma penalty_le_step : penalty x v ≤ v.step := by
  rw [penalty_apply]
  split
  · exact v.step_nonneg
  · exact le_rfl

end

variable (J : A → M.ty F) (y : A → I → M.ty F) (v : M.Place F)

lemma gain_apply :
    gain J y v = Finset.univ.sup' Finset.univ_nonempty
      fun a => M.logAbs (J a) v - penalty (y a) v := by
  simp only [gain, Cost.sup'_apply, Cost.sub_apply]

lemma le_gain (a : A) : M.logAbs (J a) v - penalty (y a) v ≤ gain J y v := by
  rw [gain_apply]
  exact Finset.le_sup' (fun a => M.logAbs (J a) v - penalty (y a) v) (Finset.mem_univ a)

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_NumberFieldJacobian
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Number-field Jacobian inequality

`NumberFieldJacobianBound` bounds the mean gain of a finite system of
logarithmic charts on a function field evaluated in an internal number
field of bounded degree. The gain includes a truncation penalty and
the bound is the log root discriminant plus an asymptotic error.

`Northcott` treats elements of bounded height.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open Module

universe u

variable {C : Type u} (M : ManySortedModel C) (F : Fam C)
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.Basic] [M.NumberFieldTheory F]

def NumberFieldJacobianBound : Prop :=
  (∃ n : ℕ, M.degree F ≤ n) →
  ∀ (H : M.R), Unlimited H →
  ∀ {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    (ev : K →+* M.ty F) (_hht : ∀ x, Modest H (M.height (ev x)))
    {I : Type} [Fintype I] [DecidableEq I] (b : Basis I K Ω[K⁄ℚ])
    {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a i, f a i ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun i => OAI.NumberTheory.Vojta.Geometry.dlog ℚ (f a i)))
    (_hJ0 : ∀ a, J a ≠ 0),
  Minor H (M.mean (gain (ev ∘ J) (fun a i => ev (f a i))) - M.disc F)

def Northcott : Prop :=
  (∃ n : ℕ, M.degree F ≤ n) →
  ∀ x : M.ty F, Limited (M.height x) → IsAlgebraic ℚ x

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_Volume
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Volume criterion for bigness

To further pin down the hypothesis "big" in Theorem A (even on
non-projective proper varieties), here is the bridge with maximal
growth of the dimension of global sections. We work on any proper
integral variety in characteristic zero.

We formulate the numerical condition without real limits: `h⁰(mL)` is
frequently bounded below by a positive constant times `m^dim`. We
also prove that then this lower bound holds eventually (changing
constant). See `big_iff_volume`, `volume_of_big`.

Proof sketch. For big L, lower-bound using a transcendence basis and
expressing it by ratios of sections. For non-big L (say L effective),
there is a rational function f transcendental over all ratios.
Spanning global sections of mL times `1,f,...,f^m` inside the function
field thus gives a space of dimension `(m+1) h⁰(mL)`. But this space
still grows at most like `m^dim`, by a box estimate using properness to
control denominators.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Volume

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence LineBundle
open Module

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
variable (π : X ⟶ Sp K) (L : X.Line)

variable [IsProper π]

include π in
lemma coe_dim : (dim X : WithBot ℕ∞) = topologicalKrullDim X := by
  let x := genericPoint X
  unfold dim
  rw [Scheme.dim_eq_height (x := x) (fun _ => (genericPoint_spec X).specializes trivial)]
  exact_mod_cast ENat.natCast_toNat (π.height_lt_top x).ne

lemma trdeg :
    letI := π.spFn.toAlgebra; Algebra.trdeg K X.Fn = dim X := by
  let x := genericPoint X
  let r : X.Fn →+* X.residueField x := IsLocalRing.residue (X.Os x)
  have h : (dim X : ℕ∞) = Order.height x := by
    exact_mod_cast (coe_dim π).trans (Scheme.dim_eq_height (x := x)
      (fun _ => (genericPoint_spec X).specializes trivial))
  have eq : X.ptRes x = X.ptFn.map r := rfl
  rw [π.height_eq_trdeg, eq, Scheme.pt.pt_map, π.pt_ptFn_sp,
    Sp.pt_map, Sp.toRingHom_pt, RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := X.Os x)),
    add_zero] at h
  exact Cardinal.toENat_eq_natCast.mp h.symm

lemma frame_bound (V : ValuationSubring X.Fn)
    (x : X.pt V) (hx : x.map (algebraMap V X.Fn) = X.ptFn)
    {u : X.Rawˣ} (hu : L.RegAt x.support u.val)
    {n : ℕ} {s : X.Raw} (hs : (L^n).Reg s) :
    ∃ z ∈ V, X.atGen s = X.atGen u.val ^ n * z := by
  let r : X.Raw := ((u^n)⁻¹).val * s
  have h : (L^n).RegAt x.support (u^n).val := hu.pow n
  have hr : X.RegAt x.support r := h.frame_iff'.mp (hs _)
  refine ⟨X.atGen r, ?_, ?_⟩
  · rw [← X.eval_ptFn, ← hx, Scheme.pt.eval_map_of_reg _ _ _ hr]
    exact (x.eval r).property
  · rw [← map_pow, ← map_mul]
    exact congrArg X.atGen (Units.mul_inv_cancel_left (u^n) s).symm

variable [CharZero K]

lemma box (f : X.Fn) :
    letI := π.spFn.toAlgebra
    ∃ W : Submodule K X.Fn, W.FG ∧
      ∀ n, ∀ a ∈ sections π (L^n), ∀ i ≤ n, a*f^i ∈ W^(n+1) := by
  let := π.spFn.toAlgebra
  have := π.essFiniteType_spFn
  have := QuasiCompact.compactSpace_of_compactSpace π
  choose u hu using L.exists_frame'
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | L.RegAt y (u x).val}) (fun x _ => (hu x).eventually)
  let g (x : X) := X.atGen (u x).val
  obtain ⟨W, hW, hb⟩ := saturation (K := K)
    ((s.finite_toSet.image g).union (s.finite_toSet.image (fun x => g x*f)))
  refine ⟨W, hW, ?_⟩
  rintro n _ ⟨t, ht, rfl⟩ i hi
  apply hb
  intro V hV
  obtain ⟨p, hp⟩ := π.extends_ptFn V hV
  obtain ⟨x, hx, hv⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p.support))
  obtain ⟨z, hz, he⟩ := frame_bound L V p hp hv ht
  change X.atGen t = g x ^ n * z at he
  rw [he]
  by_cases h : f ∈ V
  · exact ⟨_, Or.inl ⟨x, hx, rfl⟩, _, mul_mem hz (pow_mem h i), mul_assoc ..⟩
  · have nz : f ≠ 0 := fun e => h (by rw [e]; exact V.zero_mem)
    have hm := (V.mem_or_inv_mem f).resolve_left h
    refine ⟨_, Or.inr ⟨x, hx, rfl⟩, _, mul_mem hz (pow_mem hm (n-i)), ?_⟩
    rw [mul_pow, mul_mul_mul_comm _ (f ^ n), inv_pow,
      ← pow_sub₀ f nz (Nat.sub_le ..), Nat.sub_sub_self hi]

lemma finite_sections :
    letI := π.spFn.toAlgebra; Module.Finite K (sections π L) := by
  let := π.spFn.toAlgebra
  obtain ⟨W, hW, hw⟩ := box π L 0
  have := Module.Finite.iff_fg.mpr (hW.pow 2)
  have incl : sections π L ≤ W^2 := by
    intro x hx
    simpa using hw 1 x (by simpa) 0 (by decide)
  exact Submodule.finiteDimensional_of_le incl

lemma eff_iff : Eff L ↔ 0 < h0 π L := by
  let := π.spFn.toAlgebra
  have := finite_sections π L
  rw [h0, eff_iff_atGen, finrank_pos_iff, Submodule.nontrivial_iff_ne_bot,
    Submodule.ne_bot_iff]
  exact ⟨fun ⟨_, hs, h⟩ => ⟨_, ⟨_, hs, rfl⟩, h⟩, fun ⟨_, ⟨_, hs, rfl⟩, h⟩ => ⟨_, hs, h⟩⟩

lemma nonmax {f : X.Fn} (hf : Transcendental (ratioField L) f) :
    ∃ C : ℕ, ∀ n : ℕ, (n+1) * h0 π (L^n) ≤ C * (n+2)^dim X := by
  let := π.spFn.toAlgebra
  obtain ⟨W, hW, hw⟩ := box π L f
  obtain ⟨C, hC⟩ := growth hW (trdeg π).le
  refine ⟨C, fun n => le_trans ?_ (hC (n+1))⟩
  let U := sections π (L^n)
  have : Module.Finite K U := finite_sections ..
  have := Module.Finite.iff_fg.mpr (hW.pow (n+1))
  let g : (Fin (n+1) → U) →ₗ[K] ↥(W^(n+1)) :=
    { toFun := fun a => ⟨∑ i, (a i).val * f^i.val,
        sum_mem fun i _ => hw _ _ (a i).property _ (Nat.le_of_lt_succ i.isLt)⟩
      map_add' := fun _ _ => Subtype.ext (by simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun _ _ => Subtype.ext (by simp [Finset.smul_sum]) }
  rw [show (n+1) * _ = finrank K (Fin (n+1) → U) by
    rw [finrank_pi_fintype]; simp [h0, U]]
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  rw [injective_iff_map_eq_zero]
  intro a ha
  have eq : ∑ i, (a i).val * f^i.val = 0 := congrArg Subtype.val ha
  funext j
  apply Subtype.ext
  change (a j).val = 0
  by_contra nz
  let R := ratioField L
  have hi : LinearIndependent R (fun i : Fin (n+1) => f^i.val) := by
    have hind : AlgebraicIndependent R (fun _ : Unit => f) :=
      algebraicIndependent_unique_type_iff.mpr hf
    simpa [Function.comp_def] using (mon_ind hind).comp
      (fun i : Fin (n+1) => fun _ => i.val)
      (fun _ _ e => Fin.ext (congrFun e ()))
  let b (i : Fin (n+1)) : R := ⟨(a j).val⁻¹ * (a i).val, by
    obtain ⟨s, hs, es⟩ := (a j).property
    obtain ⟨t, ht, et⟩ := (a i).property
    exact ⟨n, s, t, hs, ht, by rwa [es],
      by rw [es, et, mul_right_comm, inv_mul_cancel₀ nz, one_mul]⟩⟩
  have h : ∑ i, b i • f^i.val = 0 := by
    change ∑ i, (a j).val⁻¹ * (a i).val * f^i.val = 0
    simp only [mul_assoc, ← Finset.mul_sum, eq, mul_zero]
  have hj : (a j).val⁻¹ * (a j).val = 0 :=
    congrArg Subtype.val (Fintype.linearIndependent_iff.mp hi b h j)
  exact mul_ne_zero (inv_ne_zero nz) nz hj

omit [CharZero K] in
lemma lower (h : Big L) :
    letI := π.spFn.toAlgebra
    ∀ (x : Fin (dim X) → X.Fn),
      ∃ m > 0, ∀ n ≥ m, ∃ z : X.Fn, z ≠ 0 ∧
        ∀ a : Fin (dim X) → ℕ, (∀ i, a i ≤ n/m) →
          z * ∏ i, x i ^ a i ∈ sections π (L^n) := by
  let := π.spFn.toAlgebra
  intro x
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  let s (a : Fin (dim X) → Fin 2) := ∏ i, x i ^ (a i).val
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℕ)).and (h.eventually_ratios 1 (Set.finite_range s)))
  simp only [mul_one] at hm
  have mp := (hm m le_rfl).1
  refine ⟨m, mp, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hlt : n < 2 * m
    · obtain ⟨t, -, hnz, ht⟩ := (hm n hn).2
      refine ⟨_, hnz, fun a ha => ?_⟩
      have bd : n/m < 2 := (Nat.div_lt_iff_lt_mul mp).mpr hlt
      rw [mul_comm]
      exact ht _ ⟨fun i => ⟨a i, lt_of_le_of_lt (ha i) bd⟩, rfl⟩
    · obtain ⟨z, nz, hz⟩ := ih (n-m) (by omega) (by omega)
      obtain ⟨w, nw, hw⟩ := ih m (by omega) le_rfl
      refine ⟨z*w, mul_ne_zero nz nw, fun a ha => ?_⟩
      have div : n/m = (n-m)/m+1 := by
        rw [← Nat.add_div_right _ mp, Nat.sub_add_cancel hn]
      obtain ⟨u, hu, eu⟩ :=
        hz (fun i => a i - 1) (fun i => Nat.sub_le_iff_le_add.mpr ((ha i).trans_eq div))
      obtain ⟨v, hv, ev⟩ := hw (fun i => min (a i) 1)
        (fun i => by rw [Nat.div_self mp]; omega)
      rw [← Nat.sub_add_cancel hn, pow_add]
      refine ⟨u*v, hu.mul hv, ?_⟩
      rw [map_mul, eu, ev, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by
        rw [← pow_add, show a i - 1 + min (a i) 1 = a i by omega]

theorem volume_of_big (h : Big L) :
    ∃ C : ℕ, ∀ᶠ n in atTop, n ^ dim X ≤ C * h0 π (L^n) := by
  let := π.spFn.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K X.Fn
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp (hs.cardinalMk_eq_trdeg.trans (trdeg π))
  let x := Subtype.val ∘ e.symm
  have hx : AlgebraicIndependent K x := hs.1.comp _ e.symm.injective
  obtain ⟨m, mp, hm⟩ := lower π L h x
  refine ⟨m^dim X, ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨z, nz, hz⟩ := hm n hn
  have := finite_sections π (L^n)
  let v (a : Fin (dim X) → Fin (n/m+1)) : sections π (L^n) :=
    ⟨_, hz (fun i => (a i).val) (fun i => Nat.le_of_lt_succ (a i).isLt)⟩
  have hv : LinearIndependent K v := by
    apply LinearIndependent.of_comp
      ((LinearMap.mulLeft K z⁻¹).comp (sections π (L^n)).subtype)
    change LinearIndependent K (fun a : Fin _ → Fin (n/m+1) =>
      z⁻¹ * (z * ∏ i, x i ^ (a i).val))
    simp only [inv_mul_cancel_left₀ nz]
    exact (mon_ind hx).comp (fun (a : Fin (dim X) → Fin (n/m+1)) i => (a i).val)
      (fun _ _ he => funext fun i => Fin.ext (congrFun he i))
  have hle := hv.fintype_card_le_finrank
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
  refine le_trans ?_ (Nat.mul_le_mul_left _ hle)
  rw [← mul_pow]
  exact Nat.pow_le_pow_left
    (by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul mp).mp (by simp) |>.le) _

/-- Big iff h⁰ grows like `m^dim` (lower bound infinitely often). -/
theorem big_iff_volume :
    Big L ↔ ∃ C : ℕ, ∃ᶠ n in atTop, n ^ dim X ≤ C * h0 π (L^n) := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := volume_of_big π L h
    exact ⟨C, hC.frequently⟩
  · rintro ⟨C, h⟩
    have := QuasiCompact.compactSpace_of_compactSpace π
    have := quasiSeparatedSpace_of_quasiSeparated π
    rw [big_iff]
    constructor
    · obtain ⟨n, hn, hp⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
      exact ⟨n, hp, (eff_iff π _).mpr (Nat.pos_of_mul_pos_left
        (lt_of_lt_of_le (pow_pos hp _) hn))⟩
    · constructor
      intro f
      by_contra hf
      obtain ⟨B, hB⟩ := nonmax π L hf
      obtain ⟨n, hn, hp⟩ := (h.and_eventually
        (eventually_gt_atTop (C*(B*3^dim X)))).exists
      have hle : (n+2)^(dim X) ≤ 3^(dim X) * n^(dim X) := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
      have bad := Nat.mul_le_mul_left (n+1) hn
      rw [mul_left_comm (n+1) C] at bad
      have h' := bad.trans (Nat.mul_le_mul_left _ ((hB n).trans (Nat.mul_le_mul_left _ hle)))
      rw [← mul_assoc B, ← mul_assoc C] at h'
      have := Nat.le_of_mul_le_mul_right h' (pow_pos (by omega) _)
      omega

end OAI.NumberTheory.Vojta.Geometry.Volume
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Geometry_JacobianInequality
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The generic point inequality from arithmetic Jacobians

Every rational function value has height bounded by a standard multiple
of the height `q` of a big line bundle, up to a limited term. If the
additive term `r` is unlimited, so is `H = ε * q + r`. In positive
dimension the same conclusion holds when `r` is bounded below by a
standard integer. Indeed, some rational function value at the generic
point is transcendental, so Northcott's theorem in bounded degree
forces `q` to be unlimited.

On a resolution, a logarithmic chart at the center of each place
gives two bounds. After trimming, the contact cost bounds the Jacobian
penalty. The discrepancy section compares the local frame with the
Jacobian of the chart. Averaging and applying the number field
Jacobian estimate at scale `H` gives the inequality.
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Geometry

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
  {k : Type} [Field k] [NumberField k]
  {X Y : Scheme.{0}}

open ManySortedModel
open Vojta.Geometry Vojta.Geometry.ArithmeticJacobian.Bridge
open OAI.NumberTheory.EffectiveVojta.Transfer

/- Compare height of a rational function via two sections t and s in A^n.
Locally bound log max with log price of local frame; saturating via
`mean_trim_le` gives the assertion. -/

section Atlas
variable [IsIntegral Y]
  {L : Y.Line} {f : Y ⟶ X} {D : Set X} {c : M.Cost F} {y : Y.pt (M.ty F)}

lemma trim_penalty
    (hy : y.support = genericPoint Y) (hc : ContactCost (f.pt y) D c)
    {v : M.Place F} {z : Y.pt v.O} (hz : z.map (algebraMap v.O (M.ty F)) = y)
    {n : ℕ} {a : Fin n → Y.Fn}
    (ha : z.support ∉ f ⁻¹' D → ∀ i, UnitAt z.support (a i)) :
    v.trim (penalty (y.evalFn hy ∘ a) v) ≤ v.trim (c v) := by
  have hc0 : 0 ≤ v.trim (c v) := by
    simpa using v.trim_mono (Cost.nonneg_iff.mp hc.nonneg v)
  by_cases hm : v.Moving
  · by_cases h : z.support ∈ f ⁻¹' D
    · apply (v.trim_mono (penalty_le_step ..)).trans
      exact v.trim_mono (hc.step_le v hm (f.pt z) (by rw [← Scheme.pt.pt_map, hz]) h)
    · have hi (i) : M.logAbs ((y.evalFn hy ∘ a) i) v = 0 := by
        obtain ⟨u, hu, he⟩ := ha h i
        rw [Function.comp_apply, ← he, eval_atGen, ← v.trim_moving hm (M.logAbs _ v)]
        exact (trim_eval_unit hz hu (Pi.isUnit_iff.mp u.isUnit _)).2
      rw [penalty_apply, ite_eq_left hi, map_zero]
      exact hc0
  · apply (v.trim_mono (penalty_le_step ..)).trans
    rw [v.trim_step hm]
    exact hc0

variable [CharZero Y.Fn]

noncomputable def jac (T : Atlas L (f ⁻¹' D)) (a : T.A) :=
  T.b.det (fun i => dlog ℚ (T.f a i))

lemma eval_frame (T : Atlas L (f ⁻¹' D))
    (hy : y.support = genericPoint Y) (a : T.A) :
    y.eval (T.frame a) = y.eval T.refFrame * y.evalFn hy (jac T a) := by
  rw [jac, ← (T.ratio a).2, eval_atGen, ← map_mul,
    T.refFrame.mul_inv_cancel_left]

/- Placewise comparison: the center chooses our chart.
Compare a local frame u downstairs to the chart frame upstairs using s. -/

end Atlas

end OAI.NumberTheory.EffectiveVojta.Geometry
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_237 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_116

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_AlgOps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic effective algebraic operations

Subtraction, powers, numerals, list sums/products; operations in Pi and Prod.
For integer and rational arithmetic (including casting and integer powers
etc.) see the later arithmetic file.

Automation conventions:
* Use standard notation `x + y`, `x • y`, etc.
* Bundles like `fieldOps` are convenient. We tend to state rules with small
  prerequisites (e.g., Pi multiplication just needs component multiplication).
* For relating algebra operations, the basic operation for automation is
  the **bundled** `algebraMap`; from that and multiplication, we can also
  handle scalar multiplication. (Not going in both directions.)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ## Derived operations -/

/-! ## Scalar multiplication -/

/-! ## Products -/

/-! ## Function spaces -/

/-! ## Inherited operations on subtypes

Automatic when the instances and definitional compatibilities synthesize.
If that fails, try manually with `eff_apply`, proving compatibility.
-/

/-! ## Order operations

`≤` preferred as the basic comparison for automation.
-/

/-! ## Tests -/

@[reducible, expose] noncomputable def ec86199_22628_1_114 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec86199_22628_1_102 token)

@[reducible, expose] noncomputable def ec86199_22628_1_115.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (ec86199_22628_1_53.{ec_u, ec_v} R A inst inst_1 inst_2)) B x) → A :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_68.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_118.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → Semiring.{ec_v} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (@Subalgebra.instSetLike.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2)) B x) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_55.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_119.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → Mul.{ec_v} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (ec86199_22628_1_53.{ec_u, ec_v} R A inst inst_1 inst_2)) B x) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_84.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_120.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → @Algebra.{ec_u, ec_v} R (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (@Subalgebra.instSetLike.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2)) B x) (ec86199_22628_1_41.{ec_u} R inst) (@Subalgebra.toSemiring.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2 B) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_56.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_121.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → CommSemiring.{ec_v} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (ec86199_22628_1_40.{ec_v} A inst_1)) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (ec86199_22628_1_40.{ec_v} A inst_1)) inst_2) A (@Subalgebra.instSetLike.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (ec86199_22628_1_40.{ec_v} A inst_1)) inst_2)) B x) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_52.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_123.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → Neg.{ec_v} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (ec86199_22628_1_53.{ec_u, ec_v} R A inst inst_1 inst_2)) B x) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_80.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_125.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → @Algebra.{ec_v, ec_v} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (ec86199_22628_1_40.{ec_v} A inst_1)) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (ec86199_22628_1_40.{ec_v} A inst_1)) inst_2) A (@Subalgebra.instSetLike.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (ec86199_22628_1_40.{ec_v} A inst_1)) inst_2)) B x) A (@Subalgebra.toCommSemiring.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_40.{ec_v} A inst_1) inst_2 B) (ec86199_22628_1_42.{ec_v} A inst_1) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_63.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_126.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → Add.{ec_v} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (ec86199_22628_1_53.{ec_u, ec_v} R A inst inst_1 inst_2)) B x) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_85.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_127.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_1 : CommRing.{ec_u} R) (inst_2 : CommRing.{ec_v} A) (inst_3 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2)) inst_3) ↦ ec86199_22628_1_100.{ec_u, ec_v} R A inst inst_1 inst_2 inst_3 B

@[reducible, expose] noncomputable def ec86199_22628_1_128.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (ec86199_22628_1_53.{ec_u, ec_v} R A inst inst_1 inst_2)) B x) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_1 : CommRing.{ec_u} R) (inst_2 : CommRing.{ec_v} A) (inst_3 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2)) inst_3) ↦ ec86199_22628_1_73.{ec_u, ec_v} R A inst inst_1 inst_2 inst_3 B

@[reducible, expose] noncomputable def ec86199_22628_1_129.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_1 : CommRing.{ec_u} R) (inst_2 : CommRing.{ec_v} A) (inst_3 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2)) inst_3) ↦ ec86199_22628_1_95.{ec_u, ec_v} R A inst inst_1 inst_2 inst_3 B

@[reducible, expose] noncomputable def ec86199_22628_1_132.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_1 : CommRing.{ec_u} R) (inst_2 : CommRing.{ec_v} A) (inst_3 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2)) inst_3) ↦ ec86199_22628_1_99.{ec_u, ec_v} R A inst inst_1 inst_2 inst_3 B

@[reducible, expose] noncomputable def ec86199_22628_1_133.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_2 : CommRing.{ec_u} R) (inst_3 : CommRing.{ec_v} A) (inst_4 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_2) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_3))) ↦ ec86199_22628_1_76.{ec_u, ec_v} R A inst inst_1 inst_2 inst_3 inst_4

@[reducible, expose] noncomputable def ec86199_22628_1_134.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_2 : CommRing.{ec_u} R) (inst_3 : CommRing.{ec_v} A) (inst_4 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_2) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_3))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_2) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_3)) inst_4) ↦ ec86199_22628_1_93.{ec_u, ec_v} R A inst inst_1 inst_2 inst_3 inst_4 B

@[reducible, expose] noncomputable def ec86199_22628_1_135 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec86199_22628_1_114 token token_1

@[reducible, expose] noncomputable def ec86199_22628_1_136.{ec_u} :
    (R : Type ec_u) → CommRing.{ec_u} R → CommSemiring.{ec_u} R :=
  fun (R : Type ec_u) (inst : CommRing.{ec_u} R) ↦ ec86199_22628_1_103.{ec_u} R inst

@[reducible, expose] noncomputable def ec86199_22628_1_137.{ec_v} :
    (A : Type ec_v) → CommRing.{ec_v} A → Semiring.{ec_v} A :=
  fun (A : Type ec_v) (inst : CommRing.{ec_v} A) ↦ ec86199_22628_1_104.{ec_v} A inst

@[reducible, expose] noncomputable def ec86199_22628_1_139.{ec_v} :
    (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → CommRing.{ec_v} A → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_1 : CommRing.{ec_v} A) ↦ ec86199_22628_1_113.{ec_v} A inst inst_1

@[reducible, expose] noncomputable def ec86199_22628_1_140.{ec_v} :
    (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → CommRing.{ec_v} A → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_1 : CommRing.{ec_v} A) ↦ ec86199_22628_1_106.{ec_v} A inst inst_1

@[reducible, expose] noncomputable def ec86199_22628_1_141.{ec_v} :
    (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → CommRing.{ec_v} A → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_1 : CommRing.{ec_v} A) ↦ ec86199_22628_1_110.{ec_v} A inst inst_1

@[reducible, expose] noncomputable def ec86199_22628_1_143.{ec_v} :
    (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → CommRing.{ec_v} A → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_1 : CommRing.{ec_v} A) ↦ ec86199_22628_1_105.{ec_v} A inst inst_1

@[reducible, expose] noncomputable def ec86199_22628_1_149.{ec_v} :
    (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → CommRing.{ec_v} A → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_1 : CommRing.{ec_v} A) ↦ ec86199_22628_1_109.{ec_v} A inst inst_1

@[reducible, expose] noncomputable def ec86199_22628_1_151.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (ec86199_22628_1_53.{ec_u, ec_v} R A inst inst_1 inst_2)) B x) → A :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_115.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_152.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → Neg.{ec_v} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (ec86199_22628_1_53.{ec_u, ec_v} R A inst inst_1 inst_2)) B x) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_123.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_154.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → CommSemiring.{ec_v} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (ec86199_22628_1_40.{ec_v} A inst_1)) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (ec86199_22628_1_40.{ec_v} A inst_1)) inst_2) A (@Subalgebra.instSetLike.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (ec86199_22628_1_40.{ec_v} A inst_1)) inst_2)) B x) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_121.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_155.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → @Algebra.{ec_v, ec_v} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (ec86199_22628_1_40.{ec_v} A inst_1)) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (ec86199_22628_1_40.{ec_v} A inst_1)) inst_2) A (@Subalgebra.instSetLike.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (ec86199_22628_1_40.{ec_v} A inst_1)) inst_2)) B x) A (@Subalgebra.toCommSemiring.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_40.{ec_v} A inst_1) inst_2 B) (ec86199_22628_1_42.{ec_v} A inst_1) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_125.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_157.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → Semiring.{ec_v} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (@Subalgebra.instSetLike.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2)) B x) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_118.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_159.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → Add.{ec_v} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (ec86199_22628_1_53.{ec_u, ec_v} R A inst inst_1 inst_2)) B x) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_126.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_161.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → Mul.{ec_v} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (ec86199_22628_1_53.{ec_u, ec_v} R A inst inst_1 inst_2)) B x) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_119.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_162.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → @Algebra.{ec_u, ec_v} R (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (@Subalgebra.instSetLike.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2)) B x) (ec86199_22628_1_41.{ec_u} R inst) (@Subalgebra.toSemiring.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2 B) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : CommRing.{ec_u} R) (inst_1 : CommRing.{ec_v} A) (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) ↦ ec86199_22628_1_120.{ec_u, ec_v} R A inst inst_1 inst_2 B

@[reducible, expose] noncomputable def ec86199_22628_1_163.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_1 : CommRing.{ec_u} R) (inst_2 : CommRing.{ec_v} A) (inst_3 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2)) inst_3) ↦ ec86199_22628_1_129.{ec_u, ec_v} R A inst inst_1 inst_2 inst_3 B

@[reducible, expose] noncomputable def ec86199_22628_1_164.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} (@Subtype.{ec_v + 1} A fun (x : A) ↦ @Membership.mem.{ec_v, ec_v} A (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) (@SetLike.instMembership.{ec_v, ec_v} (@Subalgebra.{ec_u, ec_v} R A (ec86199_22628_1_41.{ec_u} R inst) (ec86199_22628_1_42.{ec_v} A inst_1) inst_2) A (ec86199_22628_1_53.{ec_u, ec_v} R A inst inst_1 inst_2)) B x) :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_1 : CommRing.{ec_u} R) (inst_2 : CommRing.{ec_v} A) (inst_3 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2)) inst_3) ↦ ec86199_22628_1_128.{ec_u, ec_v} R A inst inst_1 inst_2 inst_3 B

@[reducible, expose] noncomputable def ec86199_22628_1_166.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_1 : CommRing.{ec_u} R) (inst_2 : CommRing.{ec_v} A) (inst_3 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2)) inst_3) ↦ ec86199_22628_1_132.{ec_u, ec_v} R A inst inst_1 inst_2 inst_3 B

@[reducible, expose] noncomputable def ec86199_22628_1_167.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_1 : CommRing.{ec_u} R) (inst_2 : CommRing.{ec_v} A) (inst_3 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_1) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_2)) inst_3) ↦ ec86199_22628_1_127.{ec_u, ec_v} R A inst inst_1 inst_2 inst_3 B

@[reducible, expose] noncomputable def ec86199_22628_1_168.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_2 : CommRing.{ec_u} R) (inst_3 : CommRing.{ec_v} A) (inst_4 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_2) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_3))) ↦ ec86199_22628_1_133.{ec_u, ec_v} R A inst inst_1 inst_2 inst_3 inst_4

@[reducible, expose] noncomputable def ec86199_22628_1_170.{ec_u, ec_v} :
    (R : Type ec_u) → (A : Type ec_v) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A → (inst : CommRing.{ec_u} R) → (inst_1 : CommRing.{ec_v} A) → (inst_2 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1))) → @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_1)) inst_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u) (A : Type ec_v) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u + 1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_v + 1} A) (inst_2 : CommRing.{ec_u} R) (inst_3 : CommRing.{ec_v} A) (inst_4 : @Algebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_2) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_3))) (B : @Subalgebra.{ec_u, ec_v} R A (@CommRing.toCommSemiring.{ec_u} R inst_2) (@CommSemiring.toSemiring.{ec_v} A (@CommRing.toCommSemiring.{ec_v} A inst_3)) inst_4) ↦ ec86199_22628_1_134.{ec_u, ec_v} R A inst inst_1 inst_2 inst_3 inst_4 B

@[reducible, expose] noncomputable def ec86199_22628_1_175.{ec_u} :
    (R : Type ec_u) → CommRing.{ec_u} R → CommSemiring.{ec_u} R :=
  fun (R : Type ec_u) (inst : CommRing.{ec_u} R) ↦ ec86199_22628_1_136.{ec_u} R inst

@[reducible, expose] noncomputable def ec86199_22628_1_176.{ec_v} :
    (A : Type ec_v) → CommRing.{ec_v} A → Semiring.{ec_v} A :=
  fun (A : Type ec_v) (inst : CommRing.{ec_v} A) ↦ ec86199_22628_1_137.{ec_v} A inst

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Arithmetic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective arithmetic

The usual arithmetic on naturals, integers, rationals; casts; rational
algebra map; integer powers; rounding.

As usual, natural numbers use `Eff`'s standard representation (partial
recursive programs producing them), integers are via positive/negative
parts and rationals via numerator and denominator.

Rational casts: `eff` knows rational casts to division rings and rational
algebra maps into division rings. See also `can_algebraMap_rat_enum`
(for enumerable ℚ-algebras; not automatic).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v

/-! ## Some more operations on naturals -/

/-! ## Integers -/

@[reducible] noncomputable def ec23793_2611_1_0 :
    Prop → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Prop OAI.NumberTheory.Transcendence.Effective.repProp

@[reducible] noncomputable def ec23793_2611_1_1 :
    Int → Int → Int :=
  @Max.max.{0} Int Int.instMax

@[reducible] noncomputable def ec23793_2611_1_2 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  @Neg.neg.{0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instNeg

@[reducible] noncomputable def ec23793_2611_1_3 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec23793_2611_1_4 :
    Lean.Omega.UpperBound → Lean.Omega.Constraint :=
  Lean.Omega.Constraint.mk (@Option.none.{0} Int)

@[reducible] noncomputable def ec23793_2611_1_5 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Int OAI.NumberTheory.Transcendence.Effective.repInt

@[reducible] noncomputable def ec23793_2611_1_6 :
    Int → Int :=
  @Neg.neg.{0} Int Int.instNegInt

@[reducible] noncomputable def ec23793_2611_1_7 :
    Nat → Int :=
  @Nat.cast.{0} Int instNatCastInt

@[reducible] noncomputable def ec23793_2611_1_9 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))

@[reducible] noncomputable def ec23793_2611_1_10 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))

@[reducible] noncomputable def ec23793_2611_1_11 :
    Lean.Omega.Coeffs → Lean.Omega.LinearCombo :=
  Lean.Omega.LinearCombo.mk ec23793_2611_1_10

@[reducible] noncomputable def ec23793_2611_1_14 :
    Lean.Omega.Coeffs → Lean.Omega.LinearCombo :=
  Lean.Omega.LinearCombo.mk ec23793_2611_1_9

@[reducible] noncomputable def ec23793_2611_1_18 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec23793_2611_1_10

@[reducible] noncomputable def ec23793_2611_1_19 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  @HSub.hSub.{0, 0, 0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub.{0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub)

@[reducible] noncomputable def ec23793_2611_1_20 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec23793_2611_1_9

@[reducible] noncomputable def ec23793_2611_1_21 :
    Int → Int → Int :=
  @HAdd.hAdd.{0, 0, 0} Int Int Int (@instHAdd.{0} Int Int.instAdd)

@[reducible] noncomputable def ec23793_2611_1_22 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))

@[reducible] noncomputable def ec23793_2611_1_23 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))

@[reducible] noncomputable def ec23793_2611_1_25 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  @HAdd.hAdd.{0, 0, 0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd.{0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)

@[reducible] noncomputable def ec23793_2611_1_26 :
    Int → Int → Int :=
  @HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub)

@[reducible] noncomputable def ec23793_2611_1_27 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))

@[reducible] noncomputable def ec23793_2611_1_28 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prop → Prop) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Prop (fun (b : Prop) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.repProp

@[reducible] noncomputable def ec23793_2611_1_29 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))

@[reducible] noncomputable def ec23793_2611_1_31 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))

@[reducible] noncomputable def ec23793_2611_1_32 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Nat → Prop) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp

@[reducible] noncomputable def ec23793_2611_1_34 :
    Option.{0} Int :=
  @Option.some.{0} Int ec23793_2611_1_9

@[reducible] noncomputable def ec23793_2611_1_35 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))

@[reducible] noncomputable def ec23793_2611_1_36 :
    Lean.Omega.UpperBound → Lean.Omega.Constraint :=
  Lean.Omega.Constraint.mk ec23793_2611_1_34

@[reducible] noncomputable def ec23793_2611_1_37 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_11 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_2611_1_38 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_14 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_2611_1_39 :
    Lean.Omega.UpperBound → Lean.Omega.Constraint :=
  Lean.Omega.Constraint.mk (@Option.some.{0} Int ec23793_2611_1_10)

@[reducible] noncomputable def ec23793_2611_1_40 :
    Int :=
  ec23793_2611_1_6 ec23793_2611_1_10

@[reducible] noncomputable def ec23793_2611_1_41 :
    List.{0} Int :=
  ec23793_2611_1_18 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_2611_1_42 :
    List.{0} Int :=
  ec23793_2611_1_20 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_2611_1_44 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_2611_1_37

@[reducible] noncomputable def ec23793_2611_1_45 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_2611_1_38

@[reducible] noncomputable def ec23793_2611_1_47 :
    Lean.Omega.Constraint :=
  ec23793_2611_1_39 (@Option.none.{0} Int)

@[reducible] noncomputable def ec23793_2611_1_48 :
    Option.{0} Int :=
  @Option.some.{0} Int ec23793_2611_1_40

@[reducible] noncomputable def ec23793_2611_1_49 :
    List.{0} Int → List.{0} Int :=
  @List.cons.{0} Int ec23793_2611_1_40

@[reducible] noncomputable def ec23793_2611_1_50 :
    Lean.Omega.Constraint :=
  ec23793_2611_1_4 ec23793_2611_1_34

@[reducible] noncomputable def ec23793_2611_1_51 :
    (Nat → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → Prop) ec23793_2611_1_32

@[reducible] noncomputable def ec23793_2611_1_52 :
    Lean.Omega.Constraint :=
  ec23793_2611_1_36 (@Option.none.{0} Int)

@[reducible] noncomputable def ec23793_2611_1_53 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Int → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Int (fun (a : Int) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repInt fun (x : Int) ↦ OAI.NumberTheory.Transcendence.Effective.repNat) Int.toNat

@[reducible] noncomputable def ec23793_2611_1_57 :
    Int → Int :=
  ec23793_2611_1_26 ec23793_2611_1_9

@[reducible] noncomputable def ec23793_2611_1_58 :
    List.{0} Int :=
  ec23793_2611_1_49 (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_2611_1_60 :
    Lean.Omega.Constraint :=
  ec23793_2611_1_4 ec23793_2611_1_48

@[reducible] noncomputable def ec23793_2611_1_63 :
    Lean.Omega.Constraint :=
  ec23793_2611_1_36 ec23793_2611_1_34

@[reducible] noncomputable def ec23793_2611_1_64 :
    Lean.Omega.Constraint :=
  ec23793_2611_1_39 ec23793_2611_1_34

@[reducible] noncomputable def ec23793_2611_1_65 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  ec23793_2611_1_19 ec23793_2611_1_38

@[reducible] noncomputable def ec23793_2611_1_67 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Int → Int) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Int (fun (x : Int) ↦ Int) OAI.NumberTheory.Transcendence.Effective.repInt fun (x : Int) ↦ OAI.NumberTheory.Transcendence.Effective.repInt) fun (x : Int) ↦ ec23793_2611_1_6 x

@[reducible] noncomputable def ec23793_2611_1_68 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_14 ec23793_2611_1_41

@[reducible] noncomputable def ec23793_2611_1_70 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_41

@[reducible] noncomputable def ec23793_2611_1_73 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_2611_1_68

@[reducible] noncomputable def ec23793_2611_1_74 :
    Bool :=
  Lean.Omega.Constraint.isImpossible ec23793_2611_1_64

@[reducible] noncomputable def ec23793_2611_1_76 :
    Int :=
  ec23793_2611_1_21 ec23793_2611_1_9 ec23793_2611_1_10

@[reducible] noncomputable def ec23793_2611_1_78 :
    Lean.Omega.Constraint :=
  ec23793_2611_1_39 ec23793_2611_1_48

@[reducible] noncomputable def ec23793_2611_1_79 :
    Decidable (@Eq.{1} Bool ec23793_2611_1_74 Bool.true) :=
  instDecidableEqBool ec23793_2611_1_74 Bool.true

@[reducible] noncomputable def ec23793_2611_1_81 :
    Lean.Omega.Constraint :=
  ec23793_2611_1_36 ec23793_2611_1_48

@[reducible] noncomputable def ec23793_2611_1_82 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_14 ec23793_2611_1_58

@[reducible] noncomputable def ec23793_2611_1_83 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_58

@[reducible] noncomputable def ec23793_2611_1_84 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Prop → Prop → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Prop (fun (a : Prop) ↦ Prop → Prop) OAI.NumberTheory.Transcendence.Effective.repProp fun (x : Prop) ↦ ec23793_2611_1_28) And

@[reducible] noncomputable def ec23793_2611_1_86 :
    Bool :=
  Lean.Omega.Constraint.isImpossible ec23793_2611_1_81

@[reducible] noncomputable def ec23793_2611_1_87 :
    Bool :=
  Lean.Omega.Constraint.isImpossible ec23793_2611_1_78

@[reducible] noncomputable def ec23793_2611_1_88 :
    List.{0} Int :=
  ec23793_2611_1_18 ec23793_2611_1_58

@[reducible] noncomputable def ec23793_2611_1_91 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23793_2611_1_84 OAI.NumberTheory.Transcendence.Effective.eff_and

@[reducible] noncomputable def ec23793_2611_1_93 :
    Decidable (@Eq.{1} Bool ec23793_2611_1_87 Bool.true) :=
  instDecidableEqBool ec23793_2611_1_87 Bool.true

@[reducible] noncomputable def ec23793_2611_1_95 :
    Decidable (@Eq.{1} Bool ec23793_2611_1_86 Bool.true) :=
  instDecidableEqBool ec23793_2611_1_86 Bool.true

@[reducible] noncomputable def ec23793_2611_1_96 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  ec23793_2611_1_19 ec23793_2611_1_68

@[reducible] noncomputable def ec23793_2611_1_97 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_14 ec23793_2611_1_70

@[reducible] noncomputable def ec23793_2611_1_98 :
    List.{0} Int :=
  ec23793_2611_1_18 ec23793_2611_1_70

@[reducible] noncomputable def ec23793_2611_1_99 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_2611_1_97

@[reducible] noncomputable def ec23793_2611_1_100 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_70

@[reducible] noncomputable def ec23793_2611_1_103 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_14 ec23793_2611_1_83

@[reducible] noncomputable def ec23793_2611_1_105 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ ec23793_2611_1_32) fun (x y : Nat) ↦ @LE.le.{0} Nat instLENat x y

@[reducible] noncomputable def ec23793_2611_1_106 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_83

@[reducible] noncomputable def ec23793_2611_1_109 :
    List.{0} Int :=
  ec23793_2611_1_18 ec23793_2611_1_83

@[reducible] noncomputable def ec23793_2611_1_112 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_88

@[reducible] noncomputable def ec23793_2611_1_113 :
    List.{0} Int :=
  ec23793_2611_1_20 (ec23793_2611_1_49 ec23793_2611_1_41)

@[reducible] noncomputable def ec23793_2611_1_114 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23793_2611_1_105 OAI.NumberTheory.Transcendence.Effective.eff_nat_le

@[reducible] noncomputable def ec23793_2611_1_115 :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23793_2611_1_114

@[reducible] noncomputable def ec23793_2611_1_116 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  ec23793_2611_1_19 ec23793_2611_1_97

@[reducible] noncomputable def ec23793_2611_1_117 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_14 ec23793_2611_1_100

@[reducible] noncomputable def ec23793_2611_1_119 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_100

@[reducible] noncomputable def ec23793_2611_1_120 :
    List.{0} Int :=
  ec23793_2611_1_18 ec23793_2611_1_100

@[reducible] noncomputable def ec23793_2611_1_121 :
    List.{0} Int :=
  ec23793_2611_1_20 (ec23793_2611_1_20 (ec23793_2611_1_20 ec23793_2611_1_42))

@[reducible] noncomputable def ec23793_2611_1_122 :
    List.{0} Int :=
  ec23793_2611_1_20 (ec23793_2611_1_20 (ec23793_2611_1_18 ec23793_2611_1_42))

@[reducible] noncomputable def ec23793_2611_1_124 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_98

@[reducible] noncomputable def ec23793_2611_1_125 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_2611_1_117

@[reducible] noncomputable def ec23793_2611_1_128 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_113

@[reducible] noncomputable def ec23793_2611_1_130 :
    List.{0} Int :=
  ec23793_2611_1_18 ec23793_2611_1_106

@[reducible] noncomputable def ec23793_2611_1_131 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_112

@[reducible] noncomputable def ec23793_2611_1_132 :
    List.{0} Int :=
  ec23793_2611_1_49 ec23793_2611_1_100

@[reducible] noncomputable def ec23793_2611_1_133 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_106

@[reducible] noncomputable def ec23793_2611_1_138 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_11 ec23793_2611_1_119

@[reducible] noncomputable def ec23793_2611_1_139 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_14 ec23793_2611_1_119

@[reducible] noncomputable def ec23793_2611_1_140 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  ec23793_2611_1_19 ec23793_2611_1_117

@[reducible] noncomputable def ec23793_2611_1_143 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_119

@[reducible] noncomputable def ec23793_2611_1_144 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_124

@[reducible] noncomputable def ec23793_2611_1_145 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_2611_1_139

@[reducible] noncomputable def ec23793_2611_1_147 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_2611_1_138

@[reducible] noncomputable def ec23793_2611_1_149 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_130

@[reducible] noncomputable def ec23793_2611_1_150 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_133

@[reducible] noncomputable def ec23793_2611_1_151 :
    List.{0} Int :=
  ec23793_2611_1_18 ec23793_2611_1_133

@[reducible] noncomputable def ec23793_2611_1_154 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  ec23793_2611_1_19 ec23793_2611_1_139

@[reducible] noncomputable def ec23793_2611_1_155 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_14 ec23793_2611_1_143

@[reducible] noncomputable def ec23793_2611_1_158 :
    List.{0} Int :=
  ec23793_2611_1_20 (ec23793_2611_1_20 ec23793_2611_1_121)

@[reducible] noncomputable def ec23793_2611_1_159 :
    List.{0} Int :=
  ec23793_2611_1_20 (ec23793_2611_1_20 ec23793_2611_1_120)

@[reducible] noncomputable def ec23793_2611_1_160 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_2611_1_155

@[reducible] noncomputable def ec23793_2611_1_161 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_144

@[reducible] noncomputable def ec23793_2611_1_164 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_143

@[reducible] noncomputable def ec23793_2611_1_166 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_2611_1_96 ec23793_2611_1_97)

@[reducible] noncomputable def ec23793_2611_1_167 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_14 ec23793_2611_1_150

@[reducible] noncomputable def ec23793_2611_1_169 :
    List.{0} Int :=
  ec23793_2611_1_18 ec23793_2611_1_150

@[reducible] noncomputable def ec23793_2611_1_170 :
    List.{0} Int :=
  ec23793_2611_1_20 ec23793_2611_1_150

@[reducible] noncomputable def ec23793_2611_1_171 :
    List.{0} Int :=
  ec23793_2611_1_20 (ec23793_2611_1_20 ec23793_2611_1_131)

@[reducible] noncomputable def ec23793_2611_1_172 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_11 ec23793_2611_1_164

@[reducible] noncomputable def ec23793_2611_1_173 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_14 ec23793_2611_1_164

@[reducible] noncomputable def ec23793_2611_1_174 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  ec23793_2611_1_19 ec23793_2611_1_155

@[reducible] noncomputable def ec23793_2611_1_175 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_2611_1_172

@[reducible] noncomputable def ec23793_2611_1_178 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_2611_1_173

@[reducible] noncomputable def ec23793_2611_1_180 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_2611_1_25 ec23793_2611_1_139 ec23793_2611_1_37)

@[reducible] noncomputable def ec23793_2611_1_181 :
    Lean.Omega.LinearCombo :=
  ec23793_2611_1_14 ec23793_2611_1_170

@[reducible] noncomputable def ec23793_2611_1_182 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval ec23793_2611_1_181

@[reducible] noncomputable def ec23793_2611_1_183 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_2611_1_2 ec23793_2611_1_173)

@[reducible] noncomputable def ec23793_2611_1_188 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_2611_1_65 ec23793_2611_1_155)

@[reducible] noncomputable def ec23793_2611_1_194 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_2611_1_25 ec23793_2611_1_173 ec23793_2611_1_37)

@[reducible] noncomputable def ec23793_2611_1_196 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_2611_1_140 ec23793_2611_1_138)

@[reducible] noncomputable def ec23793_2611_1_204 :
    Lean.Omega.Coeffs → Int :=
  Lean.Omega.LinearCombo.eval (ec23793_2611_1_174 ec23793_2611_1_172)

@[reducible] noncomputable def ec23793_2611_1_214 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) ↦ ec23793_2611_1_3 (Int.toNat x)

@[reducible] noncomputable def ec23793_2611_1_215 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_2611_1_1 x ec23793_2611_1_9

@[reducible] noncomputable def ec23793_2611_1_216 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) ↦ ec23793_2611_1_5 (ec23793_2611_1_6 x)

@[reducible] noncomputable def ec23793_2611_1_220 :
    (x : Int) → Decidable (@LE.le.{0} Int Int.instLEInt x ec23793_2611_1_9) :=
  fun (x : Int) ↦ Int.decLe x ec23793_2611_1_9

@[reducible] noncomputable def ec23793_2611_1_221 :
    Int → List.{0} Int → List.{0} Int :=
  fun (x : Int) ↦ @List.cons.{0} Int x

@[reducible] noncomputable def ec23793_2611_1_222 :
    Int → Nat :=
  fun (x : Int) ↦ Int.toNat (ec23793_2611_1_6 x)

@[reducible] noncomputable def ec23793_2611_1_224 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_2611_1_7 (Int.toNat x)

@[reducible] noncomputable def ec23793_2611_1_225 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_2611_1_26 x ec23793_2611_1_76

@[reducible] noncomputable def ec23793_2611_1_227 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_2611_1_57 (ec23793_2611_1_6 x)

@[reducible] noncomputable def ec23793_2611_1_228 :
    (x : Int) → Decidable (@LE.le.{0} Int Int.instLEInt (ec23793_2611_1_6 x) ec23793_2611_1_9) :=
  fun (x : Int) ↦ Int.decLe (ec23793_2611_1_6 x) ec23793_2611_1_9

@[reducible] noncomputable def ec23793_2611_1_229 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x : Int) ↦ ec23793_2611_1_3 (ec23793_2611_1_222 x)

@[reducible] noncomputable def ec23793_2611_1_232 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_2611_1_1 (ec23793_2611_1_6 x) ec23793_2611_1_9

@[reducible] noncomputable def ec23793_2611_1_233 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_6 x) ec23793_2611_1_76

@[reducible] noncomputable def ec23793_2611_1_234 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_2611_1_7 (ec23793_2611_1_222 x)

@[reducible] noncomputable def ec23793_2611_1_238 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_2611_1_21 (ec23793_2611_1_234 x) ec23793_2611_1_10

@[reducible] noncomputable def ec23793_2611_1_241 :
    Int → Int :=
  fun (x : Int) ↦ @ite.{1} Int (@LE.le.{0} Int Int.instLEInt x ec23793_2611_1_9) (ec23793_2611_1_220 x) ec23793_2611_1_9 x

@[reducible] noncomputable def ec23793_2611_1_244 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_241 x) x

@[reducible] noncomputable def ec23793_2611_1_245 :
    Int → List.{0} Int → List.{0} Int :=
  fun (x : Int) ↦ @List.cons.{0} Int (ec23793_2611_1_241 x)

@[reducible] noncomputable def ec23793_2611_1_246 :
    Int → Int :=
  fun (x : Int) ↦ @ite.{1} Int (@LE.le.{0} Int Int.instLEInt (ec23793_2611_1_6 x) ec23793_2611_1_9) (ec23793_2611_1_228 x) ec23793_2611_1_9 (ec23793_2611_1_6 x)

@[reducible] noncomputable def ec23793_2611_1_250 :
    Int → List.{0} Int → List.{0} Int :=
  fun (x : Int) ↦ @List.cons.{0} Int (ec23793_2611_1_246 x)

@[reducible] noncomputable def ec23793_2611_1_253 :
    Int → Int :=
  fun (x : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_246 x) (ec23793_2611_1_6 x)

@[reducible] noncomputable def ec23793_2611_1_255 :
    Int → List.{0} Int :=
  fun (x : Int) ↦ ec23793_2611_1_250 x (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_2611_1_266 :
    (y : Int) → Decidable (@LE.le.{0} Int Int.instLEInt y ec23793_2611_1_9) :=
  fun (y : Int) ↦ Int.decLe y ec23793_2611_1_9

@[reducible] noncomputable def ec23793_2611_1_269 :
    Int → Int :=
  fun (y : Int) ↦ ec23793_2611_1_26 y ec23793_2611_1_76

@[reducible] noncomputable def ec23793_2611_1_270 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (y : Int) ↦ ec23793_2611_1_5 (ec23793_2611_1_6 y)

@[reducible] noncomputable def ec23793_2611_1_271 :
    Int → Int :=
  fun (y : Int) ↦ ec23793_2611_1_1 y ec23793_2611_1_9

@[reducible] noncomputable def ec23793_2611_1_273 :
    Int → Int :=
  fun (y : Int) ↦ ec23793_2611_1_57 (ec23793_2611_1_6 y)

@[reducible] noncomputable def ec23793_2611_1_274 :
    Int → Int :=
  fun (y : Int) ↦ ec23793_2611_1_21 y ec23793_2611_1_10

@[reducible] noncomputable def ec23793_2611_1_275 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (y : Int) ↦ ec23793_2611_1_3 (Int.toNat y)

@[reducible] noncomputable def ec23793_2611_1_276 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_26 y x

@[reducible] noncomputable def ec23793_2611_1_280 :
    Int → Int :=
  fun (y : Int) ↦ ec23793_2611_1_7 (Int.toNat y)

@[reducible] noncomputable def ec23793_2611_1_281 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec23793_2611_1_283 :
    Int → Nat :=
  fun (y : Int) ↦ Int.toNat (ec23793_2611_1_6 y)

@[reducible] noncomputable def ec23793_2611_1_289 :
    Int → List.{0} Int → List.{0} Int :=
  fun (y : Int) ↦ @List.cons.{0} Int y

@[reducible] noncomputable def ec23793_2611_1_290 :
    Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (y : Int) ↦ ec23793_2611_1_3 (ec23793_2611_1_283 y)

@[reducible] noncomputable def ec23793_2611_1_292 :
    (y : Int) → Decidable (@LE.le.{0} Int Int.instLEInt (ec23793_2611_1_6 y) ec23793_2611_1_9) :=
  fun (y : Int) ↦ Int.decLe (ec23793_2611_1_6 y) ec23793_2611_1_9

@[reducible] noncomputable def ec23793_2611_1_294 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23793_2611_1_281 token)

@[reducible] noncomputable def ec23793_2611_1_295 :
    Int → Int :=
  fun (y : Int) ↦ ec23793_2611_1_1 (ec23793_2611_1_6 y) ec23793_2611_1_9

@[reducible] noncomputable def ec23793_2611_1_299 :
    Int → Int :=
  fun (y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_6 y) ec23793_2611_1_76

@[reducible] noncomputable def ec23793_2611_1_302 :
    Int → Int :=
  fun (y : Int) ↦ ec23793_2611_1_7 (ec23793_2611_1_283 y)

@[reducible] noncomputable def ec23793_2611_1_306 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_26 x (ec23793_2611_1_274 y)

@[reducible] noncomputable def ec23793_2611_1_308 :
    Int → Int :=
  fun (y : Int) ↦ ec23793_2611_1_21 (ec23793_2611_1_280 y) ec23793_2611_1_10

@[reducible] noncomputable def ec23793_2611_1_309 :
    Int → List.{0} Int :=
  fun (y : Int) ↦ ec23793_2611_1_289 y (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_2611_1_310 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_280 y) (ec23793_2611_1_224 x)

@[reducible] noncomputable def ec23793_2611_1_311 :
    Int → Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x y : Int) ↦ ec23793_2611_1_0 (@LE.le.{0} Int Int.instLEInt x y)

@[reducible] noncomputable def ec23793_2611_1_313 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_302 y) (ec23793_2611_1_238 x)

@[reducible] noncomputable def ec23793_2611_1_314 :
    Int → Int → List.{0} Int :=
  fun (x y : Int) ↦ ec23793_2611_1_221 x (ec23793_2611_1_309 y)

@[reducible] noncomputable def ec23793_2611_1_315 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_234 x) (ec23793_2611_1_302 y)

@[reducible] noncomputable def ec23793_2611_1_316 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_224 x) (ec23793_2611_1_308 y)

@[reducible] noncomputable def ec23793_2611_1_318 :
    Int → Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x y : Int) ↦ ec23793_2611_1_0 (@LE.le.{0} Nat instLENat (Int.toNat x) (Int.toNat y))

@[reducible] noncomputable def ec23793_2611_1_319 :
    Int → Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x y : Int) ↦ ec23793_2611_1_0 (@LE.le.{0} Nat instLENat (ec23793_2611_1_283 y) (ec23793_2611_1_222 x))

@[reducible] noncomputable def ec23793_2611_1_321 :
    Int → Int :=
  fun (y : Int) ↦ @ite.{1} Int (@LE.le.{0} Int Int.instLEInt y ec23793_2611_1_9) (ec23793_2611_1_266 y) ec23793_2611_1_9 y

@[reducible] noncomputable def ec23793_2611_1_324 :
    Int → List.{0} Int → List.{0} Int :=
  fun (y : Int) ↦ @List.cons.{0} Int (ec23793_2611_1_321 y)

@[reducible] noncomputable def ec23793_2611_1_326 :
    Int → Int :=
  fun (y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_321 y) y

@[reducible] noncomputable def ec23793_2611_1_327 :
    Int → Int :=
  fun (y : Int) ↦ @ite.{1} Int (@LE.le.{0} Int Int.instLEInt (ec23793_2611_1_6 y) ec23793_2611_1_9) (ec23793_2611_1_292 y) ec23793_2611_1_9 (ec23793_2611_1_6 y)

@[reducible] noncomputable def ec23793_2611_1_330 :
    Int → List.{0} Int :=
  fun (y : Int) ↦ ec23793_2611_1_324 y (@List.nil.{0} Int)

@[reducible] noncomputable def ec23793_2611_1_333 :
    Int → Int → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x y : Int) ↦ ec23793_2611_1_0 (And (@LE.le.{0} Nat instLENat (Int.toNat x) (Int.toNat y)) (@LE.le.{0} Nat instLENat (ec23793_2611_1_283 y) (ec23793_2611_1_222 x)))

@[reducible] noncomputable def ec23793_2611_1_334 :
    Int → List.{0} Int → List.{0} Int :=
  fun (y : Int) ↦ @List.cons.{0} Int (ec23793_2611_1_327 y)

@[reducible] noncomputable def ec23793_2611_1_335 :
    Int → Int :=
  fun (y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_327 y) (ec23793_2611_1_6 y)

@[reducible] noncomputable def ec23793_2611_1_336 :
    Int → Int → List.{0} Int :=
  fun (x y : Int) ↦ ec23793_2611_1_245 x (ec23793_2611_1_330 y)

@[reducible] noncomputable def ec23793_2611_1_338 :
    Int → Int → List.{0} Int :=
  fun (x y : Int) ↦ ec23793_2611_1_334 y (ec23793_2611_1_255 x)

@[reducible] noncomputable def ec23793_2611_1_339 :
    Int → Int → List.{0} Int :=
  fun (x y : Int) ↦ ec23793_2611_1_221 x (ec23793_2611_1_336 x y)

@[reducible] noncomputable def ec23793_2611_1_344 :
    Int → Int → List.{0} Int :=
  fun (x y : Int) ↦ ec23793_2611_1_221 x (ec23793_2611_1_338 x y)

@[reducible] noncomputable def ec23793_2611_1_349 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ Lean.Omega.Coeffs.ofList (ec23793_2611_1_289 y (ec23793_2611_1_339 x y))

@[reducible] noncomputable def ec23793_2611_1_350 :
    Int → Int → List.{0} Int :=
  fun (x y : Int) ↦ ec23793_2611_1_334 y (ec23793_2611_1_314 x y)

@[reducible] noncomputable def ec23793_2611_1_351 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_22 (ec23793_2611_1_349 x y)

@[reducible] noncomputable def ec23793_2611_1_352 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_73 (ec23793_2611_1_349 x y)

@[reducible] noncomputable def ec23793_2611_1_353 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_196 (ec23793_2611_1_349 x y)

@[reducible] noncomputable def ec23793_2611_1_354 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_23 (ec23793_2611_1_349 x y)

@[reducible] noncomputable def ec23793_2611_1_355 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_45 (ec23793_2611_1_349 x y)

@[reducible] noncomputable def ec23793_2611_1_356 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_180 (ec23793_2611_1_349 x y)

@[reducible] noncomputable def ec23793_2611_1_357 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_99 (ec23793_2611_1_349 x y)

@[reducible] noncomputable def ec23793_2611_1_358 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_44 (ec23793_2611_1_349 x y)

@[reducible] noncomputable def ec23793_2611_1_359 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_166 (ec23793_2611_1_349 x y)

@[reducible] noncomputable def ec23793_2611_1_360 :
    Int → Int → Lean.Omega.Coeffs :=
  fun (x y : Int) ↦ Lean.Omega.Coeffs.ofList (ec23793_2611_1_289 y (ec23793_2611_1_344 x y))

@[reducible] noncomputable def ec23793_2611_1_361 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_35 (ec23793_2611_1_349 x y)

@[reducible] noncomputable def ec23793_2611_1_362 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_31 (ec23793_2611_1_349 x y)

@[reducible] noncomputable def ec23793_2611_1_363 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_145 (ec23793_2611_1_349 x y)

@[reducible] noncomputable def ec23793_2611_1_364 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_73 (ec23793_2611_1_360 x y)

@[reducible] noncomputable def ec23793_2611_1_365 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_361 x y)

@[reducible] noncomputable def ec23793_2611_1_366 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_166 (ec23793_2611_1_360 x y)

@[reducible] noncomputable def ec23793_2611_1_367 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_180 (ec23793_2611_1_360 x y)

@[reducible] noncomputable def ec23793_2611_1_368 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_355 x y)

@[reducible] noncomputable def ec23793_2611_1_369 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_45 (ec23793_2611_1_360 x y)

@[reducible] noncomputable def ec23793_2611_1_370 :
    Int → Int → List.{0} Int :=
  fun (x y : Int) ↦ ec23793_2611_1_250 x (ec23793_2611_1_350 x y)

@[reducible] noncomputable def ec23793_2611_1_371 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_44 (ec23793_2611_1_360 x y)

@[reducible] noncomputable def ec23793_2611_1_372 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_145 (ec23793_2611_1_360 x y)

@[reducible] noncomputable def ec23793_2611_1_373 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_352 x y)

@[reducible] noncomputable def ec23793_2611_1_374 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_362 x y)

@[reducible] noncomputable def ec23793_2611_1_375 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_31 (ec23793_2611_1_360 x y)

@[reducible] noncomputable def ec23793_2611_1_376 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_23 (ec23793_2611_1_360 x y)

@[reducible] noncomputable def ec23793_2611_1_377 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_125 (ec23793_2611_1_349 x y))

@[reducible] noncomputable def ec23793_2611_1_378 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_22 (ec23793_2611_1_360 x y)

@[reducible] noncomputable def ec23793_2611_1_379 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_99 (ec23793_2611_1_360 x y)

@[reducible] noncomputable def ec23793_2611_1_380 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_35 (ec23793_2611_1_360 x y)

@[reducible] noncomputable def ec23793_2611_1_381 :
    Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_196 (ec23793_2611_1_360 x y)

@[reducible] noncomputable def ec23793_2611_1_382 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_125 (ec23793_2611_1_360 x y))

@[reducible] noncomputable def ec23793_2611_1_383 :
    Int → Int → Int :=
  fun (x y : Int) ↦ Lean.Omega.LinearCombo.eval ec23793_2611_1_103 (ec23793_2611_1_360 x y)

@[reducible] noncomputable def ec23793_2611_1_384 :
    Int → Int → Int → Int :=
  fun (x y : Int) ↦ ec23793_2611_1_26 (ec23793_2611_1_375 x y)

@[reducible] noncomputable def ec23793_2611_1_386 :
    Int → Int → Int :=
  fun (x y : Int) ↦ Lean.Omega.LinearCombo.eval (ec23793_2611_1_116 ec23793_2611_1_37) (ec23793_2611_1_349 x y)

/-! ## Integer powers, casts -/

/-! ## Rationals -/

/-! ## Rational actions and casts -/

/-! ## Rounding -/

/-! ## Tests -/

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarReset
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resetting a grammar

Introduce the quantitative invariants for a single grammar and the operation at
the start of each round. Most information is **demoted** to numerical state. We
retain only the "metadata" (structural parameters like temperature and additive
statistics like exponent) on the structural layer and add the local certificates
there. This keeps the structural layer extremely small: the *whole-part descriptions*
for surgery are then affordable.

The precise statement uses a `Kit.Refines` map from the new kit to the old one,
so this operation is exact. On the structural level we may have introduced
configurations with no numerical states, and for later surgery it's crucial to
certify *even those* as good panels with small cuts.

We also give initialization from a slab here.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open Function

variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}

section

variable [NeZero b] {U : Kit b D}

namespace Reset

variable (p : Reset U rate K w Z n)

variable {V : Type}

variable [Finite D]

def refines : p.deck.full.Refines U where
  toProj := p.proj
  wt _ := rfl
  bijective x := by
    apply p.proj.bijective_cfg
    intro V _ G f hv hm
    have hs := p.well.size ⟨_,hv⟩
    change (Multiset.tab f).card ≤ _ at hs
    rw [Multiset.card_tab] at hs
    obtain ⟨t,⟨ha,ht⟩,hu⟩ := p.unique_lift (p.profile ∘ f) (hv.sound rfl hm).2 hs
    refine ⟨(fun v => ⟨t v, f v, ha v⟩), ⟨(fun _ => rfl),
      p.deck.toDeck.match_full.mpr ⟨ht, (SameMatches.match_iff p.same).mp hm⟩⟩, ?_⟩
    rintro g ⟨hf,hg⟩
    have : (fun v => (g v).1) = t := hu _ ⟨
      (fun v => by rw [comp_apply, ← hf]; exact (g v).2.2),
      (p.deck.toDeck.match_full.mp hg).1⟩
    exact funext fun v => p.full_ext (congrFun this v) (hf v)

end Reset
end

/-- Reset a well-bounded kit into a cut-ready deck. -/
theorem reset [Finite D] [HasPanelCert] {U : Kit b D} (h : Well U K w Z n)
    (hw : 4 ≤ w) (hb : b ≤ n) {e : ℕ} (sep : SepScheme n rate K)
    (hsep : Nat.card sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) :
    ∃ L : CutDeck b D rate K, Nonempty (L.full.Refines U) ∧ Ready L w Z n := by
  have : NeZero b := ⟨U.pos.ne'⟩
  obtain ⟨cert⟩ := HasPanelCert.scheme n b
  obtain ⟨send,hs,h₁,h₂⟩ := Socket.recode U.sock (fun r => U.heat r ≤ 0)
  let p : Reset U rate K w Z n := {
    well := h
    cert := cert
    sep := sep
    send := send
    same := hs
    max_send := by
      intro r i
      refine (h₁ r i).trans_le ((Nat.mul_le_mul_right _ h.card).trans ?_)
      rw [show 16 = 2^4 by decide, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [two_mul, mul_add]
      have : w ≤ (K+1)*w := Nat.le_mul_of_pos_left _ (by omega)
      omega
    max_clean := by
      intro r hr i
      refine (h₂ r hr.le i).trans_le ((Nat.mul_le_mul_right _ (h.records 0)).trans ?_)
      rw [show 8 = 2^3 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  }
  exact ⟨p.deck, ⟨p.refines⟩, p.ready hb hsep hc⟩

/-! ## Initialization -/

namespace Init

variable (S : Slab b)

variable {V : Type}

variable (hb : 0 < b) {n u : ℕ} (hs : S.Small n u)

def kit : Kit b Unit where
  R := R S
  terminal r := S.terminal r.1
  bit r := S.bit r.1 r.2
  K := Dart S.V × ℕ
  sock := sock S
  pos := hb
  sound := by
    intro V _ hne G f hm hr
    have h := canonical_of S hne ⟨0,hb⟩ hm hr
    rw [Multiset.map_tab] at h
    have pm : G.Match (onPorts (socket S) fun v => (f v).1) :=
      fun d => (Socket.pair_swap.mp (hm d)).1
    obtain ⟨hi,hp⟩ := (socket_match S).transfer pm h.symm (terminal := S.terminal)
      (socket_inj S) S.panel
    refine ⟨fun _ _ e => hi ?_,hp⟩
    exact congrArg (fun p : Socket (Dart S.V × ℕ) => (p.1.1,p.2.1)) e
  charge _ := 0
  heat _ := 0
  wt r := (S.rule r.1).wt r.2
  cheap r := (hs.small r.1).wt r.2

theorem rows_map {x : Fin b → Bool} (c : (kit S hb hs).Cfg x) :
    c.rows.map Sigma.fst = Multiset.tab id := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  exact canonical_of S (hv.nonempty rfl) ⟨0,hb⟩ hm hv.roots.le

theorem good_iff (x : Fin b → Bool) (a : Assignment S) :
    Good S x a ↔ (kit S hb hs).Valid x (Multiset.tab (tile S a)) := by
  constructor
  · rintro ⟨hm,hx⟩
    refine ⟨bal_tab.mpr ⟨S.G,fun d => Socket.pair_swap.mpr ⟨socket_match S d,hm d⟩⟩,
      ?_, Knit.exposes_tab.mpr hx⟩
    exact Knit.roots_eq_of_panel (G := S.G) S.panel
  · intro hv
    obtain ⟨G,hm⟩ := hv.exists_match rfl
    have pm : G.Match (onPorts (socket S) id) :=
      fun d => (Socket.pair_swap.mp (hm d)).1
    obtain rfl := pm.unique (socket_match S) (socket_inj S)
    exact ⟨fun d => (Socket.pair_swap.mp (hm d)).2, Knit.exposes_tab.mp hv.exposes⟩

theorem value (x : Fin b → Bool) :
    S.value x = ∑ c : (kit S hb hs).Cfg x, (kit S hb hs).weight c.rows := by
  classical
  let := Fintype.ofFinite S.V
  let := Fintype.ofFinite (Assignment S)
  rw [Slab.value, finsum_eq_sum_of_fintype]
  trans ∑ a : Assignment S,
      if Good S x a then ∏ᶠ v, (S.rule v).wt (a v) else 0
  · exact Finset.sum_congr rfl fun a _ => by congr!
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Good S x) _ (by simp)]
  let f (a : {a // Good S x a}) : (kit S hb hs).Cfg x :=
    ⟨_, (good_iff S hb hs ..).mp a.2⟩
  have hf : Bijective f := by
    constructor
    · intro a c h
      have he : tile S a = tile S c :=
        Multiset.tab_ext injective_id (p := Sigma.fst)
          (fun _ => rfl) (fun _ => rfl) (congrArg Knit.Cfg.rows h)
      exact Subtype.ext (funext fun v => eq_of_heq (Sigma.mk.inj (congrFun he v)).2)
    · intro c
      obtain ⟨a,ha⟩ := tile_exists S (rows_map S hb hs c)
      exact ⟨⟨a,(good_iff S hb hs ..).mpr (ha.symm ▸ c.valid)⟩, Knit.Cfg.ext ha⟩
  refine Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ fun a => ?_
  change _ = (kit S hb hs).weight (Multiset.tab _)
  erw [Kit.weight, Multiset.map_tab, Multiset.prod_tab, finprod_eq_prod_of_fintype]
  rfl

theorem size {x : Fin b → Bool} (c : (kit S hb hs).Cfg x) :
    c.rows.card ≤ n := by
  erw [← Multiset.card_map Sigma.fst, rows_map S hb hs, Multiset.card_tab]
  exact hs.size

theorem mass {x : Fin b → Bool} (q : ℕ) (c : (kit S hb hs).Cfg x) :
    (kit S hb hs).mass q c.rows ≤ n := by
  refine le_trans ?_ (size S hb hs c)
  simp [Knit.mass, kit]

theorem well (h : n * 2^u ≤ 2^w) : Well (kit S hb hs) K w Z n where
  size := size S hb hs
  heat _ := Nat.zero_le _
  charge _ _ := by change |(0 : ℤ)| ≤ _; simp
  records t := by
    calc
      _ ≤ Nat.card (kit S hb hs).R :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ n * 2^u := card_semidirect hs.size (fun v => (hs.small v).card)
      _ ≤ 2^w := h
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))

theorem cost (m : Multiset (kit S hb hs).R) : (kit S hb hs).cost m = 0 := by
  change Multiset (R S) at m
  simp only [Knit.cost, kit]
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a m ih => rw [Multiset.map_cons, Multiset.sum_cons, zero_add, ih]

end Init

/-! ## Accounting across bundles -/

variable {I : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}

variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}

namespace Init

variable {u : ℕ} (S : ∀ i, Slab (b i)) (hb : ∀ i, 0 < b i)
    (hs : ∀ i, (S i).Small n u)

theorem bundle (hj : j ≤ 0) :
    bundleValue (fun i => kit (S i) (hb i) (hs i)) gate x j =
      (2:ℝ)^j * ((∏ i, (S i).value (x i) : ℤ) : ℝ) := by
  classical
  have ha : gate.Accept j 0 := fun _ => by simpa [gate] using hj
  simp only [bundleValue, cost, Finset.sum_const_zero, ha, ↓reduceIte]
  simp_rw [fun i => value (S i) (hb i) (hs i)]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  simp [CostGate.exponent]

theorem budgeted (h : (∑ i, b i) * n ≤ N) (hP : ∀ e, P e) :
    Budgeted (fun i => kit (S i) (hb i) (hs i)) gate x j q N P := by
  intro c _
  refine ⟨le_trans ?_ h,hP _⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (mass _ _ _ q (c i)).trans (Nat.le_mul_of_pos_left _ (hb i))

end Init

/-- The final trim to sockets that are actually used. -/
theorem Well.tiny_trim {b : ℕ} {U : Kit b D} (h : Well U K w Z n)
    {width height : ℕ} (hr : (K+1)*w + 3 ≤ width) (hz : Z ≤ 2^height) :
    Tiny U.trim width height where
  records := h.card.trans (Nat.pow_le_pow_right (by decide) (by omega))
  finiteKey := inferInstance
  alphabet := by
    calc
      _ ≤ Nat.card U.R * 8 := U.card_trim_key
      _ ≤ 2^((K+1)*w + 3) := by rw [pow_add]; exact Nat.mul_le_mul_right _ h.card
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hr
  charge r d := (h.charge r d).trans (by exact_mod_cast hz)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarStep
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A round on a bundle

All slabs use the same public gate and parameters. We analyze the catalog
outputs jointly; the volume filter in the new gate ensures we come from
old accepted structural configurations within the volume bound. In going
forward we can restrict to those inputs because any nonzero contribution
comes from a lift, on which the old volume bound is assumed. Even at
zero input weight (e.g. empty numerical lift), the clipped evaluation
holds for the whole fiber.

This file is also where we pay for unions over all data and configurations.
Finally we give the schedule for iterating, verify all asymptotic
inequalities, and assemble the compressor.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

/-! ## The round schedule -/

namespace Params

variable (p : Params)

variable (m z t : ℕ) (s : Scale)

/-! ## Iteration

All schedules depend only on parameters and round. We iterate simultaneously
over a library of slabs, but require the inequalities for *any* bundle from
that library.
-/

variable {X : Type} {b : X → ℕ}
  (S : ∀ x, Slab (b x))

namespace Plan

variable {p m z t s S} {e : ℕ} (π : p.Plan m z t s e)
include π

theorem start (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (p.Stage m z t s S 0) := by
  refine ⟨{
    D := Unit
    dim_le := by simp [dim]
    G := Init.gate
    ok := ⟨fun _ => by simp [Init.gate], fun _ => by simp [Init.gate], rfl, rfl⟩
    U := fun x => Init.kit (S x) (hb x) (hs x)
    well := fun x => ?_
    invariant := ?_
  }⟩
  · simpa [width, area] using
      Init.well (K := p.K) (Z := p.cap t s 0) (S x) (hb x) (hs x) π.initial
  · intro I _ a ha x j hj
    constructor
    · rw [Init.bundle _ _ _ hj]
      exact (Near.refl _).mono (err_nonneg _)
    · exact Init.budgeted _ _ _
        ((Nat.mul_le_mul_right _ ha).trans π.quota_start) (by simp)

theorem advance [HasPanelCert] [HasOpenLift] [SparseGenus]
    {r : ℕ} (hr : r < s.T) (u : p.Stage m z t s S r)
    (hb : ∀ x, b x ≤ area m s r)
    (sep : SepScheme (area m s r) p.rate p.K)
    (hsep : Nat.card sep.alphabet ≤ (area m s r + 2)^e) :
    Nonempty (p.Stage m z t s S (r+1)) := by
  have hw := π.basic_width r
  have h4 : 4 ≤ width t s r := by have := p.kpos; omega
  have hpos : 0 < width t s r := by omega
  choose L ref ready using fun x =>
    reset (u.well x) h4 (hb x) sep hsep (π.labels_ok hr.le u.dim_le)
  choose A h using fun x =>
    p.catalog (ready x) (π.patch _ (start_width _ _ _)) u.G
  let refines x := Classical.choice (ref x)
  let := Fintype.ofFinite u.D
  refine ⟨{
    D := Extended u.D
    dim_le := ?_
    G := p.gate (width t s r) (p.quota z s r) u.G
    ok := p.gate_ok u.ok hpos (π.depth_ok hr.le)
    U := fun x => (A x).output.full
    well := ?_
    invariant := ?_
  }⟩
  · rw [extended_card]
    exact (Nat.add_le_add_right u.dim_le 4).trans (by unfold dim; omega)
  · intro x
    unfold width cap area
    rw [pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc]
    exact (h x).well hw (π.buffer_le_cap hr.le)
  · intro I _ a ha x j hj
    obtain ⟨hn,hb⟩ := u.invariant a ha x j hj
    have hb' := hb.of_proj (fun i => (refines (a i)).toProj)
    have ht : 4*p.a*p.K * ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.mul_le_mul_left _ ha).trans (π.terminals_le_quota r)
    have ht' : ∑ i, b (a i) ≤ p.quota z s r :=
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) p.apos) p.kpos)).trans ht
    constructor
    · rw [← Kit.Refines.value (fun i => refines (a i))] at hn
      have drop := π.quota_drop hr
      exact hn.trans_budget (Step.near (fun i => h (a i)) hpos ht' u.ok hb') drop (by omega)
    · rw [ite_eq_right (by omega)]
      exact Step.budgeted (fun i => h (a i)) hpos ht (p.quota_step _ _ hr).le
        (π.depth_ok hr.le)

theorem finish (u : p.Stage m z t s S s.T) :
    Nonempty (Compression s z t S) := by
  refine ⟨{
    D := u.D
    dim := u.dim_le.trans π.dimensions
    costGate := u.G
    slope := u.ok.slope
    limit := u.ok.limit
    kit := fun x => (u.U x).trim
    tiny := fun x => (u.well x).tiny_trim π.final_width π.final_cap
    near := ?_
    bounds := ?_
  }⟩
  · intro I _ a ha x j hj
    rw [Kit.Refines.value (fun i => (u.U (a i)).trimRefines), ← p.quota_end]
    exact (u.invariant a ha x j hj).1
  · intro I _ a ha x j hj c
    change u.G.Accept j (bill c) → _
    intro h
    have hb := (u.invariant a ha x j hj).2
    rw [ite_eq_right s.T_pos.ne', quota_end] at hb
    obtain ⟨hv,hd⟩ := hb.of_proj (fun i => (u.U (a i)).trimRefines.toProj) c h
    exact ⟨(size_le_volume p.qpos c).trans hv, hd, u.ok.nonpos h⟩

theorem compress [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : ∀ n, ∃ s : SepScheme n p.rate p.K, Nat.card s.alphabet ≤ (n+2)^e)
    (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (Compression s z t S) := by
  suffices h : ∀ r ≤ s.T, Nonempty (p.Stage m z t s S r) from
    π.finish (Classical.choice (h s.T le_rfl))
  intro r hr
  induction r with
  | zero => exact π.start hb hs
  | succ r ih =>
    obtain ⟨u⟩ := ih (by omega)
    obtain ⟨sp,hsp⟩ := sep (area m s r)
    refine π.advance hr u ?_ sp hsp
    intro x
    calc
      b x ≤ Nat.card (S x).V := by
        simpa using Nat.card_le_card_of_injective _ (S x).panel.root_injective
      _ ≤ s.B m := (hs x).size
      _ ≤ _ := by simpa [area] using area_mono m s (Nat.zero_le r)

end Plan
/-! ## Comparing costs at large scales -/

open Filter

theorem large_T (i : ℕ) : ∀ᶠ s in large, i ≤ s.T :=
  eventually_comap.mpr ((eventually_ge_atTop i).mono fun _ h _ he => he.symm ▸ h)

theorem large_B (i : ℕ) : ∀ᶠ s in large, i ≤ s.B 1 := by
  filter_upwards [large_T i] with s h
  rw [s.B_one]
  exact h.trans Nat.lt_two_pow_self.le

/-- Large-scale cost bound, exponentially many in a power of T. -/
def Cost (d : ℕ) (x : Scale → ℕ) : Prop :=
  ∀ᶠ s in large, x s ≤ 2^(s.T^d)

namespace Cost

variable {d e : ℕ} {x y : Scale → ℕ}

theorem const (x : ℕ) : Cost 1 (fun _ => x) := by
  simpa [Cost, Scale.B_one] using large_B x

theorem B (i : ℕ) : Cost 2 (fun s => s.B i) := by
  filter_upwards [large_T i] with s h
  rw [s.B_eq, pow_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)

theorem budget (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => max (x s + y s) (x s * y s)) := by
  filter_upwards [hx,hy,large_T 2] with s h₁ h₂ hs
  let m := s.T^(d+e)
  have hm : 2 ≤ 2^m := by
    simpa using Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show 1 ≤ m from Nat.pow_pos s.T_pos)
  have hx' : x s ≤ 2^m := h₁.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (by omega)))
  have hy' : y s ≤ 2^m := h₂.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right s.T_pos (by omega)))
  calc
    _ ≤ 2^m * 2^m := by
      refine max_le ?_ (Nat.mul_le_mul hx' hy')
      refine (Nat.add_le_add hx' hy').trans ?_
      rw [← two_mul]
      exact Nat.mul_le_mul_right _ hm
    _ ≤ _ := by
      rw [← pow_add, ← mul_two, pow_succ]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)

theorem add (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => x s + y s) :=
  (budget hx hy).mono fun _ h => (le_max_left ..).trans h

theorem mul (hx : Cost d x) (hy : Cost e y) :
    Cost (d+e+1) (fun s => x s * y s) :=
  (budget hx hy).mono fun _ h => (le_max_right ..).trans h

theorem pow_aux (hx : Cost d x) (hy : ∀ᶠ s in large, y s ≤ s.T^e) :
    Cost (d+e) (fun s => x s ^ y s) := by
  filter_upwards [hx,hy] with s h₁ h₂
  rw [pow_add, pow_mul]
  exact (Nat.pow_le_pow_left h₁ _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) h₂)

theorem pow (hx : Cost d x) (n : ℕ) : Cost (d+1) (fun s => x s ^ n) :=
  hx.pow_aux (by simpa using large_T n)

theorem powT (hx : Cost d x) : Cost (d+1) (fun s => x s ^ s.T) :=
  hx.pow_aux (by simp)

set_option exponentiation.threshold 5000 in
theorem below (h : d ≤ 1000) : s.T^d < s.B 1 :=
  lt_of_le_of_lt
    (Nat.pow_le_pow_right s.T_pos (h.trans
      ((show 10^3 ≤ horizon by
        unfold horizon
        exact Nat.pow_le_pow_right (by decide) (by decide)).trans s.far_large)))
    s.T_small

theorem close (hx : Cost d x) (h : d ≤ 1000) :
    ∀ᶠ s in large, x s ≤ 2^(s.B 1) :=
  hx.mono fun s h' => h'.trans (Nat.pow_le_pow_right (by decide) (below s h).le)

end Cost
theorem dim_bound : ∀ᶠ s in large, dim s.T ≤ s.T^2 := by
  filter_upwards [large_T 5] with s h
  rw [pow_two]
  exact le_trans (show dim s.T ≤ 5*s.T by unfold dim; omega) (Nat.mul_le_mul_right _ h)

theorem width_end : width t s s.T = s.B (t+13) := by
  unfold width
  rw [show t+13 = 12+(t+1) by omega, s.B_add 12, s.B_eq 12, pow_mul]
  rfl

theorem width_slack (C Z : ℕ) :
    ∀ᶠ s in large, Z + C * width t s s.T ≤ s.B (t+14) := by
  filter_upwards [large_B (Z+C)] with s h
  rw [width_end, show t+14 = 1+(t+13) by omega, s.B_add 1]
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (s.B_pos _)) _

theorem initial_slack :
    ∀ᶠ s in large, s.B m * 2^(s.B t) ≤ 2^(s.B (t+1)) := by
  filter_upwards [large_T m] with s h
  rw [s.B_eq m, ← pow_add, s.B_add]
  have h' : m*s.T+1 ≤ s.B 1 :=
    lt_of_le_of_lt (show m*s.T ≤ s.T^2 by rw [pow_two]; gcongr)
      (Cost.below s (by decide))
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ (Nat.mul_le_mul_left _ h')
  rw [mul_add, mul_one]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (s.B_pos _)) _
theorem area_cost : Cost 5 (fun s => area m s s.T) :=
  (Cost.const 12).powT.mul (Cost.B m)

theorem cap_cost : Cost 5 (fun s => p.cap t s s.T) :=
  (Cost.const (p.K+2)).powT.mul (Cost.B (t+50))

theorem label_slack (e : ℕ) :
    ∀ᶠ s in large,
      overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B 1) := by
  have area := area_cost m
  have cap := cap_cost p t
  have one := Cost.const 1
  have two := Cost.const 2
  have profile :=
    (area.add one).mul (two.mul
      ((Cost.const (p.K+1)).mul (((two.mul cap).add one).pow_aux dim_bound)))
  have cert :=
    (((area.add area).add two).pow 1000).mul ((area.add two).pow e)
  have label := profile.mul cert
  exact (((label.mul ((label.mul (Cost.const 4)).pow 4)).add two).pow p.K).close (by decide)

theorem depth_slack :
    ∀ᶠ s in large,
      p.depth (width t s s.T) (p.quota z s 0) ≤ s.D := by
  have x := (Cost.const (2*p.L)).mul ((Cost.const 2).mul (Cost.B (t+13)))
  have y := (Cost.const p.a).powT.mul ((Cost.B z).mul (Cost.B 1))
  filter_upwards [(x.mul y).close (by decide)] with s h
  have h' : 2^(s.B 1) ≤ s.N :=
    Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))
  rw [width_end, depth, patchBits, quota, terminals, Nat.sub_zero, Scale.D, pow_two]
  exact le_of_eq_of_le (by ac_rfl) (Nat.mul_le_mul_left s.N (h.trans h'))
theorem plan (e : ℕ) (ha : p.a = 2^(m+1))
    (patch : ∀ᶠ w in atTop, Patch.CanExpand p.K p.M p.L p.H w) :
    ∃ T, ∀ s : Scale, T ≤ s.T → p.Plan m z t s e := by
  obtain ⟨w,hw⟩ := eventually_atTop.mp patch
  suffices h : ∀ᶠ s in large, p.Plan m z t s e by
    obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_comap.mp h)
    exact ⟨T, fun s hs => hT s.T hs s rfl⟩
  filter_upwards [large_B (4*p.a*p.K), initial_slack m t, large_B (12*p.K),
    width_slack t ((p.H+p.M)*2) (p.K*p.q^p.K + p.B), depth_slack p z t,
    label_slack p m t e, large_B w, dim_bound, width_slack t (p.K+1) 3,
    (cap_cost p t).close (by decide)]
    with s hres hini hbasic hbuf hdep hl hw' hdim hwidth hcap
  have hb : s.B 1 ≤ s.B (t+1) := s.B_mono (by omega)
  refine ⟨ha,hres,hini,hbasic.trans hb,?_,hdep,
    hl.trans (Nat.pow_le_pow_right (by decide) hb),?_,
    hdim.trans (Cost.below s (by decide)).le,?_,hcap⟩
  · rw [buffer, patchBits, ← mul_assoc]
    exact hbuf.trans (s.B_mono (by omega))
  · intro u hu
    exact hw _ (((hw'.trans hb).trans hu).trans (by unfold patchBits; omega))
  · rw [add_comm]
    exact hwidth.trans (s.B_mono (by omega))

end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

theorem PatchImpliesCompression.assemblyStep
    [HasPanelCert] [HasOpenLift] [SparseGenus] [HasSeparator] :
    PatchImpliesCompression := by
  intro patch m z t _
  obtain ⟨K,e,hK,sep⟩ := HasSeparator.scheme (12 * 2^(m+1))
  obtain ⟨M, -, exp⟩ := patch K
  let p : Grammar.Params := ⟨2^(m+1), K, M, Nat.pow_pos (by decide), hK⟩
  obtain ⟨T,hT⟩ := p.plan m z t e rfl (exp p.L p.H p.ML (p.ML.trans_le p.LH))
  exact ⟨T, fun s hs _ _ _ => (hT s hs).compress sep⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PhaseBSlabs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

namespace Starter

variable (A : Starter s)

/-! ## Slab inputs -/

variable (n : Index s)

/-! ## Canonical formatting -/

/-! ## Summary check

A zero test on one big collection of sparse emissions:
those from all rows minus those from all packets.
-/

/-! ## Grid compilation -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem slabs :
    ∃ S : (n : Index s) → Slab (terminals n),
      (∀ n, (S n).Small (s.B (10^1400)) (s.B 10000)) ∧
      (∀ j : A.Job, (S j.index).value (A.bits j) = A.factor j) := by
  choose S small value using fun n => (A.codec_fast n).slab
    ((A.lab_easy n).mono (Nat.zero_le _)) (A.wt_easy n) (A.wt_bound n)
  refine ⟨S, fun n => (small n).mono ?_ (by 
                                              exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.width s) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.width s) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 10))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000)))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000)))))),
    fun j => (value _ _).trans (A.compiled_sum j)⟩
  exact (@Nat.le_trans (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.terminals s n) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))))) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 81))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 1400) (instOfNatNat (nat_lit 1400))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_pow s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.terminals s n) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))))) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6)))) (nat_lit 4) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.terminals s n) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100)))))) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.terminals s n) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.terminals s n) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s) n) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.tape s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@Fin.val (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s) n) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@Fin.val (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s) n) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (@Nat.le_of_lt (@Fin.val (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s) n)
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s) (@Fin.isLt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.packetLimit s) n)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 960) (instOfNatNat (nat_lit 960))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 230) (instOfNatNat (nat_lit 230))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat
    (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 1100) (instOfNatNat (nat_lit 1100))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 6))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 6))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 6))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 6))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 6)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 81))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 1400) (instOfNatNat (nat_lit 1400))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 81))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 81)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 1400) (instOfNatNat (nat_lit 1400))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))

end Starter

/-! ## The compressed stage -/

namespace Stage

theorem obtain_stage (h : HasCompression) :
    ∃ T, ∀ (s : Scale), T ≤ s.T → ∀ A : Starter s, Nonempty (Stage A) := by
  obtain ⟨T, hT⟩ := h (10^1400) recutIndex 10000 (by decide)
  refine ⟨T, fun s hs A => ?_⟩
  obtain ⟨S, small, spec⟩ := A.slabs
  obtain ⟨C⟩ := hT s hs S terminals_pos small
  exact ⟨⟨S, spec, C⟩⟩

variable {A : Starter s} (E : Stage A)

/-! ## Exposing the grammar executions inward of bundle value -/

def Accept (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.Accept (A.temperature p) (E.cost p v)

def exponent (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.exponent (A.temperature p) (E.cost p v)

def term (p : A.Profile) (v : Jobs.Choices E.State p) : ℝ :=
  (2:ℝ) ^ E.exponent p v *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ℤ) : ℝ)

theorem bounds {x : s.Input} {p : A.Profile} (h : A.Allowed x p)
    {v : Jobs.Choices E.State p} (hv : E.Accept p v) :
    (∑ j : p, (v j).rows.card ≤ volume s * s.B 1) ∧
    -(s.D : ℤ) ≤ E.exponent p v ∧ E.exponent p v ≤ 0 :=
  E.C.bounds _ (A.sum_terminals h) _ _ (A.temperature_le h) v hv

theorem bundle_eq (p : A.Profile) :
    E.bundle p = ∑ᶠ v : {v // E.Accept p v}, E.term p v.val := by
  let : DecidableEq p := fun _ _ => propDecidable _
  simp only [bundle, bundleValue]
  rw [Starter.sum_mask]
  rfl

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.Refines.weight_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.cost_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.exposes_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.mass_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.roots_map _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Proj.rows_cfg _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding a compressed job execution by a multiset of rows

At a worker (given by the key and capsule length), we have a kit.
Rows are kit records, with one extra packet field. On a successful
kit execution, packets decorate designated terminal records, one
per slot (all other packet fields are blank). Each of these terminals
also acts as an **anchor**, enforcing consistency of *all* exposed
bits in its slot with the encoding of its key and packet.

Here we give additive charges for verifying an individual worker,
and prove faithful encoding and decoding (`Stage.emit`,
`Stage.faithful`, `Stage.decode`).

We keep the row structure flat so that the eventual variable-length
libraries, with a huge number of workers, will still have fast
*per-row* descriptions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

namespace Stage

variable {A : Starter s} (E : Stage A)

/-! ## Reading fields off terminal records -/

variable {n : Index s}

/-! ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit;
subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits.
-/

/-! ## Checking the knitting, on padded colors -/

variable {V : Type} [Fintype V]

/-! ## Combining local checks -/

/-- Decoding from the decorated rows.

1. Read the worker's records and use root count and socket balance to get a kit execution.
2. Each terminal is present once, so read a unique packet per slot.
3. The exposed bits agree with the packet encoding by the token inequalities.
-/
theorem decode (w : A.Worker) (m : Multiset E.Row) (hne : m ≠ 0)
    (hp : ∀ r ∈ m, E.tag r = w) (hr : E.roots m ≤ 1) (hg : E.Good m) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = m := by
  rcases w with ⟨k, n⟩
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  obtain ⟨hb, ht⟩ := (E.good_iff _).mp hg
  have htag (a) := hp (g a) (Multiset.mem_tab.mpr ⟨a, rfl⟩)
  choose f hf using show ∀ a, ∃ r, E.tile (g a) = ⟨n, r⟩ from by
    intro a
    have he : (E.tile (g a)).1 = n := congrArg Prod.snd (htag a)
    subst n; exact ⟨_, rfl⟩
  rw [E.roots_eq g f hf] at hr
  obtain ⟨x, hx⟩ := (Knit.existsUnique_valid ((E.bal_iff g f hf).mp hb)
    (by omega) (by simpa [← Multiset.card_eq_zero] using hne)).exists
  choose pick _ hpick using fun i => E.each f hx i (first s)
  let j : A.Job := ⟨k, n, fun i => E.packet (g (pick i))⟩
  have decorated : (Multiset.tab f).map (E.decorate j) = Multiset.tab g := by
    rw [Multiset.map_tab]
    refine congrArg Multiset.tab (funext fun a => Subtype.ext
      (Prod.ext (Prod.ext (congrArg Prod.fst (htag a)).symm (hf a).symm) ?_))
    let t : E.Tile := ⟨n, f a⟩
    change (if E.Anchor t then E.packet (g (pick (E.slot t))) else A.blank) = E.packet (g a)
    split
    · rename_i ha; rw [← hpick (E.slot t) a ⟨rfl, ha⟩]
    · rename_i ha
      refine ((g a).property ?_).symm
      change ¬ E.Anchor (E.tile (g a))
      rw [hf]; exact ha
  have bits := (E.tokens_iff j hx).mp (by rw [decorated]; exact ht)
  subst x
  exact ⟨j, rfl, ⟨_, hx⟩, decorated⟩

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PhaseBOutput
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: assembling the smaller soup

The public coordinates, gate dimensions and volume check are
global. The root count check is local to a key. All remaining checks
are local to a worker, i.e. key and packet count.

This file constructs the output soup `Stage.output`, and proves
its value is exactly the sum of compressed bundle values. The
re-indexing lemma is `Jobs.Faithful.tally`: the heart here is the
iff for validity at each aggregate (`aggregate_valid`) and the
ability to read out a kit execution in each valid worker fiber
(`localize`, using `Rows`).

The second half checks fast local description of this smaller soup;
we finally deduce phase B.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ### Row statistics -/

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage A)

variable (p : A.Profile) (v : Jobs.Choices E.State p)

theorem total_fee :
    Jobs.total (fun r => E.fee (E.tile r)) (E.aggregate p v) = E.cost p v := by
  rw [aggregate, Jobs.aggregate, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((v j).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl

theorem total_blend (d : E.C.D) (a : ℤ) :
    Jobs.total (fun r => E.mix r d a) (E.aggregate p v) =
      E.cost p v d + a * A.temperature p := by
  unfold mix
  rw [total_mix, total_post, ← total_at, total_fee]
  rfl

/-! ### The soup -/

attribute [local instance] OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.colorFinite
theorem localize (x : s.Input) (m : Multiset E.Row) (h : E.output.Valid x m)
    (w : A.Worker) (hne : Jobs.fiber E.tag m w ≠ 0) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = Jobs.fiber E.tag m w := by
  obtain ⟨_, _, hk, hw⟩ := (E.charges_iff x m).mp h.charges
  exact E.decode w _ hne (fun _ hr => ((Jobs.mem_fiber _).mp hr).2)
    ((E.roots_fiber ..).trans (hk _))
    (fun c => (E.total_worker m w c) ▸ hw (w, c))

/-! ### Validity of an aggregate -/

theorem tax_checks :
    (∀ d, Jobs.total (fun r => E.tax r d) (E.aggregate p v) + E.offset d ≤ 0) ↔
      Capsule.volume p ≤ quota s ∧ E.Accept p v := by
  simp only [Small, Option.forall, tax, offset, Option.elim_none, Option.elim_some,
    total_unit, total_blend, ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
  rfl

theorem aggregate_charges (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.ChargesOK x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  rw [charges_iff, key_checks, tax_checks]
  simp_rw [total_post]
  exact ⟨fun ⟨a, ⟨vol, h⟩, d, _⟩ => ⟨⟨d, vol, a⟩, h⟩, fun ⟨hp, h⟩ =>
    ⟨hp.admits, ⟨hp.volume, h⟩, hp.distinct, E.worker_checks _ _ hd⟩⟩

theorem aggregate_exponent :
    E.output.exponent (E.aggregate p v) = E.exponent p v :=
  (E.total_blend p v _ _).trans (by rw [one_mul, add_comm]; rfl)

/-- Exact public validity at output = profile validity and gate acceptance.
In particular the bounds from compression give size and exponent
bounds, *conditional* on the RHS. -/
theorem aggregate_valid (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.output.Valid x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  refine ⟨fun hv => (E.aggregate_charges p v x hd).mp hv.charges, fun h => ?_⟩
  obtain ⟨hs, hl, hu⟩ := E.bounds h.1 h.2
  exact ⟨(E.aggregate_size p v).trans_le hs,
    hl.trans_eq (E.aggregate_exponent p v).symm,
    (E.aggregate_exponent p v).trans_le hu,
    (E.aggregate_charges p v x hd).mpr h⟩

theorem aggregate_term :
    E.output.term (E.aggregate p v) = E.term p v := by
  rw [Soup.term, aggregate_exponent, aggregate, Jobs.aggregate,
      Starter.weights_sum, term]
  refine congrArg (_ * ·) (congrArg Int.cast (Finset.prod_congr rfl fun j _ => ?_))
  rw [Soup.weights, emit, Multiset.map_map]
  rfl

/-- Reassembly, exactly. -/
theorem value_eq (x : s.Input) :
    E.output.val x = E.value x := by
  refine (E.faithful.tally _ _ (A.Allowed x) E.Accept (E.localize x)
    (fun p h _ _ e => h.distinct (congrArg Prod.fst e))
    (fun p hd v => E.aggregate_valid p v x hd)).trans ?_
  refine finsum_congr fun p => ?_
  rw [bundle_eq]
  exact finsum_congr fun _ => E.aggregate_term _ _

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec

/-! ### Gate fees -/

/-! ### Local checks -/

/-! ### Exterior charges -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem fast : E.output.FastB := by
  obtain ⟨he, hs⟩ := E.mix_fast E.gate.τ (a := 1) (by decide)
  exact ⟨{
    row := E.rowCodec
    key := A.data.key
    coord := E.coordCodec
    row_fast := E.row_fast
    key_fast := (A.data.key_fast.widen widen).mono (by 
                                                         exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
    coord_fast := E.coord_fast
    key_easy := E.key_easy
    threshold_easy := E.threshold_easy
    weight_easy := (E.any_amount E.score).mono (s.B_pos _)
    exp_small r := (hs r).trans (by 
                                      exact (@Nat.le_trans (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 270) (instOfNatNat (nat_lit 270)))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 270) (instOfNatNat (nat_lit 270))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 270) (instOfNatNat (nat_lit 270))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600)))))) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
    exp_easy := he.mono (by 
                              exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
    charge_emits := E.charge_emits
    ext_emits := E.ext_emits
  }⟩

end Stage

/-- Second cut completed. -/
theorem assemblyStep : CompressionImpliesPhaseB := by
  intro h
  obtain ⟨T, hT⟩ := Stage.obtain_stage h
  refine ⟨T, ?_⟩
  rintro s hs A small ⟨f⟩
  obtain ⟨E⟩ := hT s hs ⟨A, small, f⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end


