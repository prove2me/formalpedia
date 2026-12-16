-- Prove2me | Definitions.hex_f0.hex_7d.Def_OAIQ844VE261
-- name    : OAIQ844VE261
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:21:21.714925+00:00
-- url     : https://prove2.me/theorems/f07de297-a5c1-5c29-8e05-fcfd38b28b32
-- title:
--   Definitions bundle OAIQ844VE261 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 281 declarations of OpenAI's Lean: 248 definitions, 1 inductive type or structure and 32 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Geometry.GenericPointInequality`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_945_1_108`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1001`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1004`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1010`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1012`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1013`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1015`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1017`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1019`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1020`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_1021`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_581`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_583`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_585`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_598`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_599`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_601`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_605`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_606`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_607`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_608`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_609`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_611`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_612`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_613`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_614`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_615`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_616`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_617`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_620`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_621`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_622`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_623`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_624`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_625`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_626`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_628`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_629`, `OAI.NumberTheory.Transcendence.Effective.ec91050_2532_1_630` and 209 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_Geometry_GenericPointInequality`, `EffectiveVojta_Geometry_HeightCosts`, `EffectiveVojta_Geometry_JacobianInequality`, `EffectiveVojta_InterpretingHeights`, `EffectiveVojta_Jacobian_ChartBound`, `Transcendence_Eff_Finsupp`, `Transcendence_QC_Comparison`, `Transcendence_RingSh_Restriction`, `Vojta_Comparison_LineBundle`, `Vojta_Comparison_Variety`, `Vojta_FixedRank_Comparison`, `Vojta_FixedRank_Fibre`, `Vojta_Geometry_Comparison_LineBundles`, `Vojta_Geometry_Comparison_TensorProduct`, `Vojta_Geometry_LineBundle_InvertibleSheaves`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE246`, `OAIQ844VE247`, `OAIQ844VE248` and `OAIQ844VE249` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE274` and `OAIQ844VE275`.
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
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Laurent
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
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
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
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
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
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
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
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Interval.Finset.Fin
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
import Mathlib.RingTheory.PrincipalIdealDomain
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
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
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
import Definitions.hex_1d.hex_28.Def_OAIQ844VE246
import Definitions.hex_5c.hex_b5.Def_OAIQ844VE247
import Definitions.hex_26.hex_85.Def_OAIQ844VE248
import Definitions.hex_ca.hex_73.Def_OAIQ844VE249

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Comparison_LineBundles
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Meaning of the Line representation

Explicit Mathlib comparison, to facilitate audit of the headline statements.

A line is interpreted as a sheaf of modules (`X.Modules` in Mathlib), with each stalk
identified with a copy of the stalk of the structure sheaf as module
(by a different basis at each point). This uses `modFunctor` from Transcendence,
part of a categorical equivalence.

The bridge below spells out:

* These are invertible sheaves, i.e. locally isomorphic to the structure sheaf
  (using restrictions to opens as over-sites), and this is exhaustive up to iso.
* Isomorphism is what it should be.
* A raw section is regular iff it corresponds to a section.
* 1, tensor product and pullback.

In particular, all invertible sheaves are covered. There is no need to rely
on particular presentations of line bundles by e.g. divisors or
linear combinations of embeddings.
-/

section
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

open Bridge

structure LineMeaning : Prop where
  cover {X : Scheme.{0}} (N : X.Modules) :
    (∃ L : X.Line, Nonempty (sheaf L ≅ N)) ↔
      ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
        Nonempty (SheafOfModules.over N U ≅ SheafOfModules.unit _)
  iso {X : Scheme.{0}} (L K : X.Line) :
    L.Isomorphic K ↔ Nonempty (sheaf L ≅ sheaf K)
  section_iff {X : Scheme.{0}} (L : X.Line) (U : X.Opens) (s : X.Raw) :
    L.RegOn U s ↔ ∃ t : Γ(sheaf L, U), ∀ x hx, eval L t x hx = s x
  one (X : Scheme.{0}) :
    Nonempty (sheaf (1 : X.Line) ≅ SheafOfModules.unit X.ringCatSheaf)
  tensor {X : Scheme.{0}} (L K : X.Line) :
    Nonempty (sheaf (L * K) ≅ Bridge.tensor (sheaf L) (sheaf K))
  unitOpen {X : Scheme.{0}} (L : X.Line) (s : X.Raw) (hs : L.Reg s) (x : X) :
    x ∈ X.unitOpen s ↔ IsUnit (s x)
  at_iff {X : Scheme.{0}} (L : X.Line) (s : X.Raw) (x : X) :
    L.RegAt x s ↔ ∃ U : X.Opens, x ∈ U ∧ L.RegOn U s
  from_unit {X : Scheme.{0}} (L K : X.Line) (u : X.Rawˣ) (hu : (K / L).Reg (u : X.Raw)) :
    ∃ e : sheaf L ≅ sheaf K, MulBy e u
  to_unit {X : Scheme.{0}} (L K : X.Line) (e : sheaf L ≅ sheaf K) :
    ∃ u : X.Rawˣ, (K / L).Reg (u : X.Raw) ∧ MulBy e u
  pullback {X Y : Scheme.{0}} (f : X ⟶ Y) (L : Y.Line) :
    ∃ e : (Scheme.Modules.pullback f).obj (sheaf L) ≅ sheaf (f.lineMap L),
      ∀ (U : Y.Opens) (s : Γ(sheaf L, U)) (x : X) (hx : f x ∈ U),
        eval (f.lineMap L) (U := f ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ e.hom).app U s) x hx =
            f.stalkMap x (eval L s (f x) hx)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_RingSh_Restriction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison for restriction to opens

For a ring sheaf comparison `e : Realization R R'` on a topological
space and an open subset `U`, `e.overEquivalence U` compares concrete
modules on the subspace with Mathlib sheaves of modules on the slice
site. Compatible with restriction and unit object.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory TopologicalSpace Opposite

universe v w

variable {X : Type} [TopologicalSpace X]

open TopSite

namespace RingSh.Realization

variable {R : RingSh.{0, v} (TopSite X)} {R' : Sheaf (Opens.grothendieckTopology X) RingCat}
variable (e : Realization R R')

def overCompare (U : Opens X) :
    onSetFunctor.{v, w} R U ⋙ (e.overEquivalence U).functor ≅
    e.modFunctor ⋙ SheafOfModules.overFunctor R' U :=
  let E := Opens.sheafOfModulesEquivOver.{w} (X := TopCat.of X) U R'
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (e.overRestrict U).symm E.inverse ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ E.unitIso.symm ≪≫ Functor.rightUnitor _

def overIso (U : Opens X) (M : ModSh R) :
    (e.overEquivalence U).functor.obj (M.onSet U) ≅ (e.modFunctor.obj M).over U :=
  (e.overCompare U).app M

variable {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{v}} (e : Realization R R')

def overUnitIso (U : Opens X) :
    (e.overEquivalence U).functor.obj (R.onSet U).self ≅ SheafOfModules.unit (R'.over U) :=
  e.overIso U R.self ≪≫ (SheafOfModules.overFunctor R' U).mapIso e.unitIso

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_QC_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison of quasi-coherent sheaves and vector bundles

For the equivalence `RingSh.Realization.modEquivalence`, we show compatibility
with the predicates QC, FT, FP, VB: the first three correspond exactly to
Mathlib's quasi-coherence, finite-type and finite-presentation conditions;
VB corresponds to finite presentation plus local freeness.

See the `qc_iff`, `ft_iff`, `fp_iff`, `vb_iff` lemmas in namespace `QC.Bridge`.
They take an arbitrary identification, so can also be used for modules
constructed by the inverse functor, with `i` the counit.

We spell out the specialization to the equivalence for a scheme.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory Limits SheafOfModules

namespace QC.Bridge

universe u
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0, u} (TopSite X)}
variable {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
variable (e : RingSh.Realization R R')
variable {M : ModSh.{0, u, u} R} {M' : SheafOfModules.{u} R'} (i : e.modFunctor.obj M ≅ M')

-- sheafification at universe u
open scoped ToposInterop

variable (U : Opens X) (I J : Type u)

/-- The corresponding identification on the open. -/
def onIso : (e.overEquivalence U).functor.obj (M.onSet U) ≅ M'.over U :=
  e.overIso U M ≪≫ (overFunctor R' U).mapIso i

end QC.Bridge
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_InvertibleSheaves
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Realizing `X.Line` as mathlib invertible sheaves

We collect bridges here, as a convenience for checking statement meaning.
`realize` associates a mathlib `X.Modules` object (sheaf of modules for the
structure sheaf) to the line bundle model `X.Line`. In particular:

* The modules realizable this way, up to isomorphism, are exactly the
  invertible sheaves (*i.e.*, locally isomorphic to the unit).
* The notion of isomorphism is the expected one.
* Pullback/product correspond to pullback/tensor.
* Raw regular sections correspond to global sections; evaluation at each
  point corresponds to taking the germ.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry.Line

variable {X Y : Scheme.{0}}

lemma freeOn_iff {M : ModSh.{0, 0, 0} X.𝒪} {F : X.Modules}
    (i : X.modFunctor.obj M ≅ F) (U : X.Opens) :
    M.FreeOn U Unit ↔ Nonempty (SheafOfModules.over F U ≅ .unit _) := by
  rw [QC.Bridge.freeOn_iso_iff]
  obtain ⟨e⟩ := (QC.Bridge.freeOn_iso_iff U Unit).mp (X.𝒪.freeOn_self U)
  let E := X.ringRealization.overEquivalence U
  let s := E.functor.mapIso e ≪≫ X.ringRealization.overUnitIso U
  let t := QC.Bridge.onIso X.ringRealization i U
  constructor
  · rintro ⟨f⟩
    exact ⟨t.symm ≪≫ E.functor.mapIso f.symm ≪≫ s⟩
  · rintro ⟨f⟩
    exact ⟨E.fullyFaithfulFunctor.preimageIso (s ≪≫ f.symm ≪≫ t.symm)⟩

/-- Realizable up to isomorphism iff locally isomorphic to the structure sheaf.
The opens live in the usual Zariski site (`over U` is restriction to the site
of opens over `U`). -/
theorem exists_iff (F : X.Modules) :
    (∃ L : X.Line, Nonempty (realize L ≅ F)) ↔
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (SheafOfModules.over F U ≅ .unit _) := by
  constructor
  · rintro ⟨L, ⟨i⟩⟩ x
    obtain ⟨V, hx, h⟩ := LineBundle.freeAt L x
    obtain ⟨U, hle, ho, hx⟩ := mem_nhds_iff.mp hx
    exact ⟨⟨U, ho⟩, hx, (freeOn_iff i _).mp (h.mono hle)⟩
  · intro h
    let M := X.modEquivalence.inverse.obj F
    let i : X.modFunctor.obj M ≅ F := X.modEquivalence.counitIso.app F
    have hM (x : X) : M.FreeAt x Unit := by
      obtain ⟨U, hx, e⟩ := h x
      exact ⟨U, U.isOpen.mem_nhds hx, (freeOn_iff i U).mpr e⟩
    obtain ⟨L, ⟨e⟩⟩ := ModSh.exists_lineBundle_iff.mpr hM
    exact ⟨L, ⟨X.modFunctor.mapIso e.toIso ≪≫ i⟩⟩

end OAI.NumberTheory.Vojta.Geometry.Line
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Comparison_TensorProduct
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bridge on line bundles: proof -/

open OAI.NumberTheory.Transcendence CategoryTheory AlgebraicGeometry
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry

open Bridge
variable {X : Scheme.{0}}

lemma sections (L : X.Line) (U : X.Opens) (s : X.Raw) :
    L.RegOn U s ↔ ∃ t : Γ(sheaf L, U), ∀ x hx, eval L t x hx = s x := by
  have h (t : Γ(sheaf L, U)) x hx : eval L t x hx = (X.modSec L.toMod U t x ⟨hx⟩ : X.Os x) :=
    X.modStalk_germ L.toMod U x hx t
  constructor
  · intro hs
    let z : L.toMod.Sec U := Sheets.mkSec _ _ (Sheets.regOn_iff_good.mp hs)
    refine ⟨(X.modSec L.toMod U).symm z, fun x hx => ?_⟩
    rw [h, AddEquiv.apply_symm_apply]
    rfl
  · rintro ⟨t, ht⟩
    let z := X.modSec L.toMod U t
    apply Sheets.regOn_iff_good.mpr
    have e : z.app = fun x _ => s x := by
      funext x hx
      exact (h t x hx.down).symm.trans (ht _ _)
    exact e ▸ z.good

theorem lineMeaning : LineMeaning where
  cover N := Line.exists_iff N
  iso _ _ := Line.isomorphic_iff
  section_iff := sections
  one X := ⟨X.modUnitIso⟩
  tensor {X} L K := by
    obtain ⟨e⟩ := Line.realize_mul L K
    exact ⟨e ≪≫ (X.ringRealization.tensorComparison (X := TopSite X)
      (R' := X.sheaf) L.toMod K.toMod
      (RingSh.Realization.modSheafifyAdj (X := TopSite X) X.sheaf)).symm⟩
  unitOpen _ _ hs _ := hs.mem_unitOpen
  at_iff _ _ _ := ⟨LineBundle.RegAt.exists_regOn, by rintro ⟨U, hx, hr⟩; exact hr hx⟩
  from_unit {X} L K u h := by
    have h' := LineBundle.principal_mul_eq_iff.mpr h
    let g := LineBundle.equivOfPrincipal (L := L) (K := K) u h'
    refine ⟨X.modFunctor.mapIso g.toIso, fun x a =>
      (X.modStalk_map g.toHom x a).trans
        (LineBundle.equivOfPrincipal_apply (L := L) (K := K) u h' _ _)⟩
  to_unit {X} L K e := by
    let i : L.toMod ≅ K.toMod := X.modEquivalence.fullyFaithfulFunctor.preimageIso e
    have eq : X.modFunctor.mapIso i = e := by ext : 1; simp [i]
    rw [← eq]
    obtain ⟨u, h, E⟩ := LineBundle.exists_unit_of_equiv (L := L) (K := K)
      (ModSh.Equiv.ofBijective i.hom ((ModSh.isIso_iff_bijective _).mp i.isIso_hom))
    exact ⟨u, LineBundle.principal_mul_eq_iff.mp h, fun x a =>
      (X.modStalk_map i.hom x a).trans (E x _)⟩
  pullback f L := by
    let u := f.map𝒪.mapLine L
    have : IsIso u.schemePullArrow :=
      u.isIso_schemePullArrow.mpr (f.map𝒪.isBC_mapLine L)
    refine ⟨(asIso u.schemePullArrow :), fun U s x hx => ?_⟩
    erw [u.homEquiv_schemePullArrow]
    unfold eval trivialization
    erw [Scheme.modStalk_germ, Scheme.modStalk_germ]
    rfl

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ844VE.Vojta_Comparison_LineBundle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passage to the Mathlib-only formulation: representation of lines -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (lineMeaning)
open Geometry.Bridge (sheaf trivialization eval)

variable {X Y : Scheme.{0}}
variable {L L' : X.Line} {M N : X.Modules}

lemma isLine_iff_exists_representation : IsLine M ↔ ∃ L, Represents L M :=
  (lineMeaning.cover M).symm.trans
    (exists_congr fun _ => ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩)

lemma represents_sheaf (L : X.Line) : Represents L (sheaf L) := ⟨Iso.refl _⟩

lemma Represents.line (h : Represents L M) : IsLine M := isLine_iff_exists_representation.mpr ⟨L, h⟩

lemma Represents.trans (h : Represents L M) (e : M ≅ N) : Represents L N :=
  let ⟨i⟩ := h; ⟨e.symm ≪≫ i⟩

lemma Represents.congr (h : Represents L M) (e : L.Isomorphic L') : Represents L' M := by
  obtain ⟨i⟩ := (lineMeaning.iso _ _).mp e
  obtain ⟨j⟩ := h
  exact ⟨j ≪≫ i⟩

lemma Represents.pull (h : Represents L M) (f : Y ⟶ X) : Represents (f.lineMap L) (pb f M) := by
  obtain ⟨i⟩ := h
  obtain ⟨j, _⟩ := lineMeaning.pullback f L
  exact ⟨(Scheme.Modules.pullback f).mapIso i ≪≫ j⟩

open MonoidalCategory in
lemma Represents.mul (h : Represents L M) (h' : Represents L' N) :
    Represents (L * L') (tensor M N) := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := h'
  obtain ⟨k⟩ := lineMeaning.tensor L L'
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let i' : presheaf M ≅ presheaf (sheaf L) :=
    (Scheme.Modules.toPresheafOfModules X).mapIso i
  let j' : presheaf N ≅ presheaf (sheaf L') :=
    (Scheme.Modules.toPresheafOfModules X).mapIso j
  exact ⟨F.mapIso (i' ⊗ᵢ j') ≪≫ k.symm⟩

lemma Represents.pow (h : Represents L M) (n : ℕ) : Represents (L ^ n) (tensorPow M n) := by
  unfold tensorPow
  induction n with
  | zero =>
    obtain ⟨i⟩ := lineMeaning.one X
    rw [pow_zero]
    exact ⟨i.symm⟩
  | succ n ih =>
    erw [pow_succ, Function.iterate_succ_apply']
    exact ih.mul h

/-! ### Stalk coordinates -/

open scoped Classical

theorem raw_regOn (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) :
    L.RegOn U (raw e s) :=
  (lineMeaning.section_iff ..).mpr ⟨_, fun x hx => (raw_eval e s x hx).symm⟩

theorem lift_section (e : M ≅ sheaf L) {U : X.Opens} {r : X.Raw} (hr : L.RegOn U r) :
    ∃ s : Γ(M, U), ∀ x ∈ U, raw e s x = r x := by
  obtain ⟨t, h⟩ := (lineMeaning.section_iff ..).mp hr
  obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app U)).2 t
  exact ⟨s, fun x hx => (raw_eval ..).trans (h x hx)⟩

theorem lift_global (e : M ≅ sheaf L) {r : X.Raw} (hr : L.Reg r) :
    ∃ s : Γ(M, ⊤), raw e s = r := by
  obtain ⟨s, h⟩ := lift_section (U := ⊤) e (hr.regOn _)
  exact ⟨s, funext fun x => h x trivial⟩

theorem raw_reg (e : M ≅ sheaf L) (s : Γ(M, ⊤)) : L.Reg (raw e s) :=
  fun _ => raw_regOn e s trivial

/-! ### Line of a divisor -/

lemma lineOf_iff {D : X.IdealSheafData} (h : IsEffectiveCartier D) :
    LineOf D M ↔ Represents (Geometry.cartierLine D) M := by
  have hc := (effectiveCartier_iff D).mp h
  have cut := Geometry.cuts_cartier hc
  constructor
  · rintro ⟨hm, s, hs⟩
    obtain ⟨L, hL⟩ := isLine_iff_exists_representation.mp hm
    obtain ⟨e⟩ := hL
    have hL : Represents L M := ⟨e⟩
    refine hL.congr (cut.isomorphic ⟨raw_reg e s, fun x => ?_⟩ hc).symm
    obtain ⟨f, eq, _⟩ := hs x
    obtain ⟨u, hu, h⟩ := change_basis (coord e x) f
    erw [h, Ideal.span_singleton_mul_left_unit hu, raw_coord] at eq
    exact eq
  · intro h
    refine ⟨h.line, ?_⟩
    obtain ⟨e⟩ := h
    obtain ⟨s, hs⟩ := lift_global e cut.reg
    refine ⟨s, fun x => ⟨coord e x, ?_⟩⟩
    dsimp only
    erw [raw_coord, hs]
    exact ⟨cut.stalk x, (hc.principal x).of_le_span (cut.stalk x).le⟩

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Geometry_GenericPointInequality
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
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

variable (M F)

/-- Bound for the log canonical height at a generic point of bounded degree. -/
def GenericPointInequality : Prop :=
  ∀ (_hdeg : ∃ n : ℕ, M.degree F ≤ n)
    {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} (π : X ⟶ Sp k)
    [IsProper π] [Smooth π] [IsIntegral X]
    {D : X.IdealSheafData} (_hD : Vojta.HasNormalCrossings D)
    {A : X.Modules} (_hline : Vojta.IsLine A) (_hb : Vojta.Big π A)
    {x : X.pt (M.ty F)} (_hx : x.support = genericPoint X)
    {p q : M.R} (_hp : Price x (Vojta.FixedRank.logCanonicalBundle π D) p) (_hq : Price x A q)
    {c} (_hc : ContactCost x D.support c) {ε : ℚ} (_he : 0 < ε)
    {r : M.R} (_hr : Unlimited r ∨
      (0 < topologicalKrullDim X ∧ ∃ n : ℕ, -(n : M.R) ≤ r)),
    p ≤ M.mean c + M.disc F + ε * q + r

end OAI.NumberTheory.EffectiveVojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Geometry_HeightCosts
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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

variable {z : X.pt v.O} {L : X.Line} {s : X.Raw} {u : X.Rawˣ}

open Vojta Vojta.Comparison

lemma Price.descend (f : Y ⟶ X) [IsProper f]
    {y : Y.pt (M.ty F)} {L : X.Modules} {h : M.R}
    (hp : Price y (pb f L) h) :
    Price (f.pt y) L h := by
  intro A r
  obtain ⟨g, hg, hc⟩ := hp (r.pull f)
  refine ⟨g, hg, ?_⟩
  intro v z hz u hu
  obtain ⟨w, rfl, hw⟩ := (f.existsUnique_val z y hz.symm).exists
  rw [y.eval_pt f]
  exact hc v w hw (Units.map f.rawMap.toMonoidHom u) (hu.pull f _)

lemma Price.cancel {L P N : X.Modules} {p n : M.R}
    (hP : Price x P p) (hN : Price x N n)
    (hNline : Vojta.IsLine N) (hiso : Nonempty (Vojta.tensor L N ≅ P)) :
    Price x L (p - n) := by
  intro A r
  obtain ⟨B, r'⟩ := isLine_iff_exists_representation.mp hNline
  obtain ⟨g, rfl, hg⟩ := hN r'
  obtain ⟨k, rfl, hk⟩ := hP ((r.mul r').trans hiso.some)
  refine ⟨k - g, M.mean_sub .., ?_⟩
  intro v z hz u hu
  obtain ⟨t, ht⟩ := B.exists_frame' z.support
  rw [Cost.sub_apply, map_sub, hg v z hz t ht, hk v z hz (u * t) (hu.mul ht),
    Units.val_mul, map_mul, M.logAbs_mul (eval_unit_ne_zero x _) (eval_unit_ne_zero x _),
    Cost.add_apply, map_add, add_sub_cancel_right]

end OAI.NumberTheory.EffectiveVojta.Geometry
end

section
-- module Solutions.OAIQ844VE.Vojta_Comparison_Variety
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Variety facts and log canonical line -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (lineMeaning logMeaning volumeSpec)
open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}}
variable {L L' : X.Line} {M N : X.Modules}

variable {k : Type} [Field k] {π : X ⟶ sp k}

/-! ### Positivity -/

lemma Represents.dimensionOfSections_eq (h : Represents L M) (π : X ⟶ sp k) :
    dimensionOfSections π M = Geometry.h0 π L := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := global_iso π e
  let := globals π M
  let := globals π (sheaf L)
  exact f.finrank_eq

lemma Represents.big_iff [CharZero k] (π : X ⟶ sp k) [IsProper π] [IsIntegral X] (h : Represents L M) :
    OAI.NumberTheory.Vojta.Big π M ↔ Geometry.Big L := by
  obtain ⟨d, hd, hiff, _⟩ := (volumeSpec π L).growth
  have e (n) := (h.pow n).dimensionOfSections_eq π
  simp_rw [Big, e, ← hd, hiff]
  simp

/-! ### Uniqueness of the canonical bundle -/

variable [CharZero k] [IsIntegral X]

lemma canonical [IsProper π] [Smooth π] :
    Canonical π (sheaf (Geometry.canonical π)) := by
  obtain ⟨n, M, _, h, l, a, hA⟩ := (logMeaning π).canonical
  exact ⟨(represents_sheaf _).line, n, M, h, l, ⟨a.app, a.natural⟩,
    fun N b => hA N ⟨b.app, b.natural⟩⟩

lemma logCanonical_iff [IsProper π] [Smooth π] {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    IsLogCanonicalBundle π D M ↔ Represents (Geometry.logCanonical π D.support) M := by
  obtain ⟨_, eff, e⟩ := divisor π h
  let L := Geometry.canonical π
  let B := Geometry.cartierLine D
  have eq : Geometry.logCanonical π D.support = L * B :=
    congrArg (fun I => L * Geometry.cartierLine I) e.symm
  rw [eq]
  constructor
  · rintro ⟨_, _, k, b, ⟨i⟩⟩
    exact (Represents.mul (canonical_unique k canonical) ((lineOf_iff eff).mp b)).trans i.symm
  · rintro ⟨i⟩
    obtain ⟨j⟩ := (represents_sheaf L).mul (represents_sheaf B)
    exact ⟨_, _, canonical, (lineOf_iff eff).mpr (represents_sheaf _), ⟨i ≪≫ j.symm⟩⟩

theorem represents_logCanonicalBundle (π : X ⟶ sp k) [IsProper π] [Smooth π] {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    Represents (Geometry.logCanonical π D.support) (logCanonicalBundle π D) :=
  (logCanonical_iff h).mp
    (Classical.epsilon_spec (p := IsLogCanonicalBundle π D)
      ⟨_, (logCanonical_iff h).mpr (represents_sheaf _)⟩)

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_FixedRank_Comparison
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing canonical bundles

On a smooth proper integral variety in characteristic zero, the cotangent
sheaf has rank equal to the Krull dimension. Consequently requiring this
equality gives the same predicate on log canonical bundles, and so the same
choice of bundle, for a normal crossings divisor.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.FixedRank

open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}} {k : Type} [Field k] {π : X ⟶ sp k} {M : X.Modules}

variable [CharZero k] [IsIntegral X]

lemma canonical [IsProper π] [Smooth π] :
    Canonical π (sheaf (Geometry.canonical π)) := by
  obtain ⟨n, A, d, h, l, a, hA⟩ := (Geometry.logMeaning π).canonical
  exact ⟨(Comparison.represents_sheaf _).line, n, A, d, h, l, ⟨a.app, a.natural⟩,
    fun N b => hA N ⟨b.app, b.natural⟩⟩

lemma logCanonical_iff [IsProper π] [Smooth π] {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    IsLogCanonicalBundle π D M ↔ Vojta.IsLogCanonicalBundle π D M := by
  constructor
  · rintro ⟨K, B, k, b, i⟩
    exact ⟨K, B, k.forget_rank, b, i⟩
  · rw [Comparison.logCanonical_iff h]
    obtain ⟨_, eff, e⟩ := Comparison.divisor π h
    let L := Geometry.canonical π
    let B := Geometry.cartierLine D
    have eq : Geometry.logCanonical π D.support = L * B :=
      congrArg (fun I => L * Geometry.cartierLine I) e.symm
    rw [eq]
    rintro ⟨i⟩
    obtain ⟨j⟩ := (Comparison.represents_sheaf L).mul (Comparison.represents_sheaf B)
    exact ⟨_, _, canonical, (Comparison.lineOf_iff eff).mpr (Comparison.represents_sheaf _),
      ⟨i ≪≫ j.symm⟩⟩

lemma logCanonicalBundle_eq (π : X ⟶ sp k) [IsProper π] [Smooth π] {D : X.IdealSheafData}
    (h : HasNormalCrossings D) : logCanonicalBundle π D = Vojta.logCanonicalBundle π D := by
  have eq : IsLogCanonicalBundle π D = Vojta.IsLogCanonicalBundle π D :=
    funext fun _ => propext (logCanonical_iff h)
  unfold logCanonicalBundle Vojta.logCanonicalBundle
  rw [eq]

theorem represents_logCanonicalBundle (π : X ⟶ sp k) [IsProper π] [Smooth π]
    {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    Comparison.Represents (Geometry.logCanonical π D.support) (logCanonicalBundle π D) := by
  rw [logCanonicalBundle_eq π h]
  exact Comparison.represents_logCanonicalBundle π h

end OAI.NumberTheory.Vojta.FixedRank
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Geometry_JacobianInequality
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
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

/-- Arithmetic Jacobian estimates imply the external geometric inequality. -/
theorem genericPointInequality_of_numberFieldJacobianBound [M.Saturated]
    (hjac : NumberFieldJacobianBound M F) (northcott : Northcott M F) :
    GenericPointInequality M F := by
  intro hdeg k _ _ X π _ _ _ D hD A hline hb x hx p q hp hq c hc ε he r hr
  obtain ⟨A', hA'⟩ := Vojta.Comparison.isLine_iff_exists_representation.mp hline
  obtain ⟨hH, hm⟩ := scale northcott hdeg π hx
    ((hA'.big_iff π).mp hb) (hq hA') he hr
  obtain ⟨Y, _, f, _, y, hy, rfl, hsubset, _, _, L, T, s, hs, hs'⟩ :=
    resolve ((Vojta.Comparison.normalCrossings_iff π D).mp hD).1 hx
  rw [add_assoc]
  apply atlas_bound hjac hdeg (f ≫ π) hy hc
    (hp (Vojta.FixedRank.represents_logCanonicalBundle π hD)) T hs hs' hH
  intro a
  obtain ⟨b, h⟩ := hsubset (Set.mem_range_self a)
  rw [← h]
  exact hm _

end OAI.NumberTheory.EffectiveVojta.Geometry
end

section
-- module Solutions.OAIQ844VE.Vojta_FixedRank_Fibre
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fibre bases that compute section values by evaluation -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules (pullback pullbackPushforwardAdjunction)
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.FixedRank

open Comparison
open Geometry (lineMeaning)
open Geometry.Bridge (sheaf)

variable {X Y : Scheme.{0}} {R : Type} [CommRing R]
variable {M N : X.Modules} {U : X.Opens}

variable {L : X.Line}

/-- Represent a pullback. -/
lemma pull_rep (f : Y ⟶ X) (e : M ≅ sheaf L) :
    ∃ d : pb f M ≅ sheaf (f.lineMap L),
      ∀ U (s : Γ(M, U)) y, f y ∈ U → raw d (pull f s) y = f.rawMap (raw e s) y := by
  obtain ⟨p, hp⟩ := lineMeaning.pullback f L
  refine ⟨(pullback f).mapIso e ≪≫ p, fun U s y hy => ?_⟩
  erw [raw_eval _ (pull f s) y hy, Scheme.Hom.rawMap_apply, raw_eval _ _ _ hy]
  refine Eq.trans ?_ (hp _ _ _ hy)
  erw [Adjunction.homEquiv_unit]
  change Geometry.Bridge.eval _ (p.hom.app _ (((pullback f).map e.hom).app _ (pull f s))) y hy = _
  erw [pull_app]
  rfl

variable [IsLocalRing R]

open IsLocalRing

lemma exists_basis (e : M ≅ sheaf L) (x : X.pt R) :
    ∃ c : Fibre M x.hom ≃ₗ[R] R, ∀ U (s : Γ(M, U)) h,
      c (value s x.hom h) = x.eval (raw e s) := by
  obtain ⟨d, hd⟩ := pull_rep x.hom e
  let g := (pb x.hom M).presheaf.germ ⊤ (closedPoint R) trivial
  let b := coord d (closedPoint R)
  let i : O (X := sp R) (closedPoint R) ≃+* R :=
    (stalkClosedPointIso _).commRingCatIsoToRingEquiv
  have hm (r : R) (v : Fibre M x.hom) : i (b (g (r • v))) = r • i (b (g v)) := by
    unfold g
    erw [fibre_smul r v, germ_smul, b.map_smul, smul_eq_mul, smul_eq_mul, map_mul]
    congr 1
    exact (ConcreteCategory.congr_hom (germ_stalkClosedPointIso_hom (.of R))
      _).trans ((Scheme.ΓSpecIso (.of R)).inv_hom_id_apply r)
  let c : Fibre M x.hom →ₗ[R] R :=
    { toFun := fun v => i (b (g v))
      map_add' := fun _ _ => by erw [map_add, map_add, map_add]
      map_smul' := hm }
  refine ⟨.ofBijective c (i.bijective.comp (b.bijective.comp (fibre_germ_bijective _))),
    fun U s h => ?_⟩
  change i (b (g _)) = _
  unfold g
  erw [value, TopCat.Presheaf.germ_res_apply, raw_coord, hd U s _ (h trivial)]
  rfl

end OAI.NumberTheory.Vojta.FixedRank
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_InterpretingHeights
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of generating systems

`Generator.valueLists_eq` identifies the possible lists of values with
unit multiples of the evaluation tuple in line bundle coordinates.
Such lists always exist and give the same height. The height is invariant
under extension of algebraic fields.
-/

section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)

open scoped OAI.NumberTheory.Vojta.FixedRank

namespace OAI.NumberTheory.EffectiveVojta

variable {Y : Scheme.{0}} (G : Generator Y) {L : Y.Line}

section
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem Generator.valueLists_eq (e : G.L ≅ sheaf L) (y : Y.pt R) :
    G.valueLists y =
      {vs | ∃ u : Rˣ, vs = List.ofFn (fun i => u.val * y.eval (raw e (G.s i)))} := by
  obtain ⟨b, hb⟩ := FixedRank.exists_basis e y
  ext
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨u, hu, eq⟩ := change_basis b f
    refine ⟨hu.unit, congrArg List.ofFn (funext fun i => ?_)⟩
    rw [values, eq, hb ⊤ (G.s i) le_rfl]
    rfl
  · rintro ⟨u, rfl⟩
    refine ⟨b.trans (.smulOfUnit u), congrArg List.ofFn (funext fun i => ?_)⟩
    rw [values, LinearEquiv.trans_apply, hb ⊤ (G.s i) le_rfl]
    rfl

end

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer Jacobian estimate from absence of gluing seeds

A counterexample on a family of charts over the rationals yields a seed
with explicit degree and height bounds.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Real (exp)

section
variable {n c H : ℝ}

@[reducible] noncomputable def ec97860_945_1_108 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2596465346753247938176445455728640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2596465346753247938176445455728640) ec97860_945_1_20) :=
  fun (n : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2596465346753247938176445455728640) ec97860_945_1_20 (ec97860_945_1_51 n) (ec97860_945_1_82 n)

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Finsupp
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective finitely supported functions

Builds on the sparse representation, including semidecidable equality
over semidecidable label and coefficient types.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open _root_.OAI.NumberTheory.Transcendence.Effective.Vector


variable {ι M : Type*} [AddCommMonoid M]

universe u_3 u_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_581.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_494.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_583.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_501.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_585.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_504.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_598.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_522.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_599.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_526.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_601.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_525.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_605.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_530.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_606.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) b) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) b)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_531.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_607.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_540.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_608.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_536.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_609.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_539.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_611.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_535.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_612.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_537.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_613.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) M (ec91050_2532_1_431.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_534.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_614.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_2532_1_301.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_533.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_615.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_541.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_616.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_554.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_617.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_552.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_620.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_546.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_621.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_558.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_622.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_560.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_623.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_562.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_624.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_542.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_625.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_575.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_626.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_567.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_628 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_561 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_629.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_573.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_630.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_577.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_632 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_579 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_633.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_548.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_635.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_553.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_636.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_543.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_637.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_570.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_638.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_559.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_641.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_572.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_643.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_581.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_644.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_569.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_645.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_550.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_646.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_547.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_647.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_576.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_648.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_571.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_649.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_544.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_650.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_549.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_651.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_580.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_656.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_585.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_660.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_583.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_669.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_601.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_670.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_599.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_671.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_598.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_677.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_608.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_679.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_609.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_680.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_607.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_681.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) b) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) b)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_606.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_682.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_2532_1_301.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_614.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_683.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_611.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_684.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) M (ec91050_2532_1_431.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_613.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_685.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_612.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_686.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_646.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_687.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_617.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_688 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_632 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_690.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_621.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_692.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_633.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_693.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_620.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_694.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_643.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_695.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_641.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_696.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_615.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_698.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_623.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_699.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_635.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_700.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_616.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_706.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_638.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_707.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_645.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_708.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_626.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_709.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_622.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_711.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_629.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_712.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_644.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_714.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_650.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_715.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_649.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_716.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_630.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_718.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_637.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_719.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_648.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_720 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_628 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_721.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_624.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_722.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_625.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_724.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_647.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_725.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_651.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_726.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_636.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_728.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_660.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_734.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_656.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_740.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_708.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_741.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_694.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_742.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (g : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_698.{ec_u_3, ec_u_4} ι M h a b g

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_743.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_685.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_744.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_679.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_745.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_683.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_746.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_680.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_747.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_700.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_749 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_720 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_751.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (a_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_716.{ec_u_3, ec_u_4} ι M h a b a_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_752.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_744.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_753.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_745.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_754.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_746.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_755.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_743.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_756.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_747.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_759 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_749 token token_1 token_2 token_3 token_4 token_5

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_763.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_669.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_764.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_670.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_766.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_671.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_769.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_679.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_770.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) b) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) b)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_681.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_772.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_677.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_773.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_685.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_775.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_687.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_776.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_695.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_777.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_725.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_778.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_718.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_779.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_708.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_780.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_709.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_781.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_726.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_783.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_721.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_784.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_711.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_786 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_720 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_787.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_692.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_788.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_696.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_790.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_690.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_791.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_716.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_794.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_719.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_796.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_699.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_798.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_694.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_799.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_698.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_802.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_714.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_804.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_734.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_807.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_728.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_810.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_799.{ec_u_3, ec_u_4} ι M h a b x (ec91050_2532_1_781.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_811.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_799.{ec_u_3, ec_u_4} ι M h a b x (ec91050_2532_1_794.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_815.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_779.{ec_u_3, ec_u_4} ι M h a b (ec91050_2532_1_811.{ec_u_3, ec_u_4} ι M h a b x)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_816.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_790.{ec_u_3, ec_u_4} ι M h a b (ec91050_2532_1_811.{ec_u_3, ec_u_4} ι M h a b x)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_817.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_779.{ec_u_3, ec_u_4} ι M h a b (ec91050_2532_1_810.{ec_u_3, ec_u_4} ι M h a b x)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_818.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_790.{ec_u_3, ec_u_4} ι M h a b (ec91050_2532_1_810.{ec_u_3, ec_u_4} ι M h a b x)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_821.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ OAI.NumberTheory.Transcendence.Effective.semi (∀ (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))), @Eq.{ec_u_3 + 1} ι (ec91050_2532_1_798.{ec_u_3, ec_u_4} ι M h a b (x x_1)) (ec91050_2532_1_798.{ec_u_3, ec_u_4} ι M h a b x_1))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_822.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_796.{ec_u_3, ec_u_4} ι M h a b fun (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Eq.{ec_u_3 + 1} ι (ec91050_2532_1_798.{ec_u_3, ec_u_4} ι M h a b (x x_1)) (ec91050_2532_1_798.{ec_u_3, ec_u_4} ι M h a b x_1))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_823.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ OAI.NumberTheory.Transcendence.Effective.semi (∀ (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))), @Eq.{ec_u_4 + 1} M (ec91050_2532_1_817.{ec_u_3, ec_u_4} ι M h a b x x_1) (ec91050_2532_1_815.{ec_u_3, ec_u_4} ι M h a b x x_1))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_824.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_796.{ec_u_3, ec_u_4} ι M h a b fun (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Eq.{ec_u_4 + 1} M (ec91050_2532_1_817.{ec_u_3, ec_u_4} ι M h a b x x_1) (ec91050_2532_1_815.{ec_u_3, ec_u_4} ι M h a b x x_1))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_825.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ OAI.NumberTheory.Transcendence.Effective.semi (And (∀ (i : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))), @Eq.{ec_u_3 + 1} ι (ec91050_2532_1_798.{ec_u_3, ec_u_4} ι M h a b (x i)) (ec91050_2532_1_798.{ec_u_3, ec_u_4} ι M h a b i)) (∀ (i : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))), @Eq.{ec_u_4 + 1} M (ec91050_2532_1_817.{ec_u_3, ec_u_4} ι M h a b x i) (ec91050_2532_1_815.{ec_u_3, ec_u_4} ι M h a b x i)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_826.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (∀ (i : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))), @Eq.{ec_u_3 + 1} ι (ec91050_2532_1_798.{ec_u_3, ec_u_4} ι M h a b (x i)) (ec91050_2532_1_798.{ec_u_3, ec_u_4} ι M h a b i)) fun (x_1 : ∀ (i : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))), @Eq.{ec_u_3 + 1} ι (ec91050_2532_1_798.{ec_u_3, ec_u_4} ι M h a b (x i)) (ec91050_2532_1_798.{ec_u_3, ec_u_4} ι M h a b i)) ↦ ec91050_2532_1_823.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_827.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_764.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_828.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_766.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_830.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_763.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_834.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) b) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) b)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_770.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_835.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_769.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_836.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_772.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_837.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_773.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_839.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_787.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_841.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_791.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_843.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_798.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_844.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_777.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_849.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_788.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_850.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_783.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_851.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_775.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_852.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_784.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_853.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_780.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_854.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_776.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_855.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_778.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_857.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_817.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_858.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_823.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_859.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_816.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_863.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_825.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_865.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_824.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_866.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_802.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_867.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_826.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_868.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_821.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_869.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_822.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_870.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_818.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_871.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_807.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_873.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_815.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_874 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_786 token token_1 token_2 token_3 token_4 token_5

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_876.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_804.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_880 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec91050_2532_1_874 token token_1 token_2 token_3 token_4 token_5)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_896.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_843.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_897.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_830.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_898.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_827.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_900.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_841.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_902.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_855.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_903.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_843.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_904.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_850.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_905.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_852.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_907.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_900.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_909.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_903.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_910.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_871.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_911 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_880 token token_1 token_2 token_3 token_4 token_5

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_912.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_900.{ec_u_3, ec_u_4} ι M h a b (x x_1)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_913.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_903.{ec_u_3, ec_u_4} ι M h a b (x x_1)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_914.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_897.{ec_u_3} ι h_1 (ec91050_2532_1_909.{ec_u_3, ec_u_4} ι M h a b x)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_915.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_897.{ec_u_3} ι h_1 (ec91050_2532_1_913.{ec_u_3, ec_u_4} ι M h a b x x_1)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_916.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Eq.{ec_u_3 + 1} ι (ec91050_2532_1_913.{ec_u_3, ec_u_4} ι M h a b x x_1) (ec91050_2532_1_909.{ec_u_3, ec_u_4} ι M h a b x_1))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_917.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_898.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_919.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_904.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_921.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_905.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_923.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_902.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_924.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_910.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_926.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_907.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_927 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_911 token token_1 token_2 token_3 token_4 token_5 token_6

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_928.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_913.{ec_u_3, ec_u_4} ι M h a b x x_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_929.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_912.{ec_u_3, ec_u_4} ι M h a b x x_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_930.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_914.{ec_u_3, ec_u_4} ι M h h_1 a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_933.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_915.{ec_u_3, ec_u_4} ι M h h_1 a b x x_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_937.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_828.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_938.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_827.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_941.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_835.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_943.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_837.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_946.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_853.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_947.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_851.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_949.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_844.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_951.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_854.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_952.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_841.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_954.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_865.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_959.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_873.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_960.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_859.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_961 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_880 token token_1 token_2 token_3 token_4 token_5

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_963.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_870.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_965 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_874 token token_1 token_2 token_3 token_4 token_5

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_969.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_876.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_971.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_857.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_974.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_858.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_980.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_937.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_981.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_938.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_983.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_943.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_984.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_941.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_986.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_951.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_987.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_946.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_991.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_949.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_992.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_947.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_998 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_965 token token_1 token_2 token_3 token_4 token_5

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1001.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_960.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1004.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_963.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1010 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_961 token token_1 token_2 token_3 token_4 token_5

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1012.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_969.{ec_u_3, ec_u_4} ι M h h_1 a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1013.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_952.{ec_u_3, ec_u_4} ι M h a b x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1015.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_971.{ec_u_3, ec_u_4} ι M h a b x x_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1017.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_959.{ec_u_3, ec_u_4} ι M h a b x x_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1019.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (x_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Eq.{ec_u_4 + 1} M (ec91050_2532_1_1015.{ec_u_3, ec_u_4} ι M h a b x x_1) (ec91050_2532_1_1017.{ec_u_3, ec_u_4} ι M h a b x x_1))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1020.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_980.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1021.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_981.{ec_u_4} M h

universe u_5

universe u_6

end OAI.NumberTheory.Transcendence.Effective
end
end
end


