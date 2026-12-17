-- Prove2me | Definitions.hex_b8.hex_7a.Def_OAIQ844VE428
-- name    : OAIQ844VE428
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T23:30:48.27256+00:00
-- url     : https://prove2.me/theorems/b87a7d97-5f7f-5e5a-a06e-92b0bf480f7a
-- title:
--   Definitions bundle OAIQ844VE428 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 536 declarations of OpenAI's Lean: 525 definitions and 11 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_259`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_260`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_261`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_262`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_264`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_265`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_266`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_267`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_268`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_269`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_270`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_272`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_273`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_274`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_275`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_276`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_277`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_278`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_279`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_280`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_281`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_282`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_283`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_284`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_285`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_286`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_287`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_289`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_325`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_326`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_328`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_329`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_330`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_331`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_332`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_333`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_334`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_335`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_336`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_17222_1_347` and 485 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Algorithm_GenericContradiction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Algorithm/GenericContradiction.lean), [`EffectiveVojta_HomogeneousContactTest`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HomogeneousContactTest.lean), [`EffectiveVojta_PolynomialEncoding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/PolynomialEncoding.lean), [`Transcendence_Eff_External`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/External.lean), [`Transcendence_Eff_MvPolynomial`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/MvPolynomial.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE422` and `OAIQ844VE423` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE433`, `OAIQ844VE434` and `OAIQ844VE437`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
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
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.OfFn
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
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Cone.Extension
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
import Mathlib.Analysis.Polynomial.Norm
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
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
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
import Mathlib.Data.List.Forall2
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
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.PrimitiveElement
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
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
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
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.WithBotTop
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
import Mathlib.RingTheory.Congruence.Hom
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
import Mathlib.RingTheory.Flat.TorsionFree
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructible
import Mathlib.Topology.ContinuousMap.Algebra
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
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_dc.hex_d1.Def_OAIQ844VE422
import Definitions.hex_7c.hex_36.Def_OAIQ844VE423

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_MvPolynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective multivariate polynomials

* Basic operations inherited from add-monoid algebras. Does not require
  decidable equality on the variables. If the variables and coefficients
  have semidecidable equality, so do polynomials.
* `can_sparse` or `eff_destruct!`: write as a sum of monomials.
  `can_induction`: zero, constants, add and multiply-by-variable.
* `can_liftAdd` for additive functions, `can_lift` for ring homs.
* Substitution, renaming, some degree and support operations,
  and various equivalences for rearranging variables.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Mv

open MvPolynomial


universe u_1 u_2

universe u_3

universe u_4

@[reducible] noncomputable def ec33358_17222_1_259.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_216.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_189.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_187.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_222.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_260.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_261.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_139.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_262.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_135.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_264.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_265.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Mul.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_162.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_266.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_160.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_267.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_183.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_268.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_138.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_269 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_17222_1_243 token)

@[reducible] noncomputable def ec33358_17222_1_270.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_104.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_141.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_272.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (x : Nat) → OfNat.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) x → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_119.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_273.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17222_1_169.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17222_1_274.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_161.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_275.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_17222_1_112.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_276.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_201.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_277.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17222_1_166.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17222_1_278.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Option.{ec_u_2} σ → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_205.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_279.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (@Polynomial.semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_280.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_144.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_281.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17222_1_146.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17222_1_282.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_184.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_283.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_124.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_284.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_285.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_167.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_286.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17222_1_150.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17222_1_287.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h))) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@Polynomial.semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h))) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17222_1_133.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.algebraOfAlgebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_141.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_189.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_289.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → One.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_173.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_325.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_284.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_326.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_251.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_328.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_17222_1_239.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_17222_1_329.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_276.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_330.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_268.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_331.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17222_1_281.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17222_1_332.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_260.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_333.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_252.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_334.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_261.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_335.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Option.{ec_u_2} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : Option.{ec_u_2} σ) ↦ ec33358_17222_1_246.{ec_u_2} σ h x

@[reducible] noncomputable def ec33358_17222_1_336.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_257.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_347.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Option.{ec_u_2} σ → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_332.{ec_u_1, ec_u_2} R σ h) → (σ → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_332.{ec_u_1, ec_u_2} R σ h)) → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_332.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (x : Option.{ec_u_2} σ) ↦ @Option.elim.{ec_u_2, (max ec_u_1 ec_u_2) + 1} σ (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_332.{ec_u_1, ec_u_2} R σ h)) x

@[reducible] noncomputable def ec33358_17222_1_348.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Option.{ec_u_2} σ → (σ → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_332.{ec_u_1, ec_u_2} R σ h)) → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_332.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (x : Option.{ec_u_2} σ) ↦ ec33358_17222_1_347.{ec_u_1, ec_u_2} R σ h x (ec33358_17222_1_334.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_349 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_17222_1_269 token token_1

@[reducible] noncomputable def ec33358_17222_1_351.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_17222_1_328.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_17222_1_352.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_332.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_353.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17222_1_331.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17222_1_355.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Option.{ec_u_2} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : Option.{ec_u_2} σ) ↦ ec33358_17222_1_335.{ec_u_2} σ h x

@[reducible] noncomputable def ec33358_17222_1_356.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_329.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_357.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_336.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_358.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_333.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_359.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_330.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_361.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Option.{ec_u_2} σ → (σ → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_332.{ec_u_1, ec_u_2} R σ h)) → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_332.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (x : Option.{ec_u_2} σ) ↦ ec33358_17222_1_348.{ec_u_1, ec_u_2} R σ h x

@[reducible] noncomputable def ec33358_17222_1_372.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17222_1_353.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17222_1_373.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : σ) ↦ ec33358_17222_1_351.{ec_u_2} σ h x

@[reducible] noncomputable def ec33358_17222_1_374.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_356.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_375.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_352.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_376.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_358.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_377.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (x : σ) ↦ ec33358_17222_1_376.{ec_u_1, ec_u_2} R σ h x

@[reducible] noncomputable def ec33358_17222_1_383 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_17222_1_269 token token_1

@[reducible] noncomputable def ec33358_17222_1_385.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_375.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_386.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : σ) ↦ ec33358_17222_1_373.{ec_u_2} σ h x

@[reducible] noncomputable def ec33358_17222_1_388.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17222_1_372.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17396_1_0 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_17396_1_1 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.first OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec33358_17396_1_2 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec33358_17396_1_3.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} (Option.{ec_u_2} α) (@OAI.NumberTheory.Transcendence.Effective.repOption.{ec_u_2} α inst) (@Option.none.{ec_u_2} α)

@[reducible] noncomputable def ec33358_17396_1_4.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_17396_1_3.{ec_u_2} OAI.NumberTheory.Transcendence.Effective.can_none.{ec_u_2}

@[reducible] noncomputable def ec33358_17396_1_5.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} (α → Option.{ec_u_2} α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, ec_u_2} α (fun (val : α) ↦ Option.{ec_u_2} α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repOption.{ec_u_2} α inst) (@Option.some.{ec_u_2} α)

@[reducible] noncomputable def ec33358_17396_1_6.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_17396_1_5.{ec_u_2} OAI.NumberTheory.Transcendence.Effective.can_some.{ec_u_2}

@[reducible] noncomputable def ec33358_17396_1_7.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec33358_17396_1_6.{ec_u_2} OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec33358_17396_1_12.{ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (R : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (CommSemiring.{ec_u_1} R) fun [inst_1 : CommSemiring.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} (@RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R inst_1)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R inst_1))) (@OAI.NumberTheory.Transcendence.Effective.repRingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R inst_1)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R inst_1)) inst inst) (@Algebra.algebraMap.{ec_u_1, ec_u_1} R R inst_1 (@CommSemiring.toSemiring.{ec_u_1} R inst_1) (@Algebra.id.{ec_u_1} R inst_1))

@[reducible] noncomputable def ec33358_17396_1_17.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (β : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_2 + 1) ((max ec_u_1 ec_u_2) + 1)} (Option.{ec_u_2} α → β → (α → β) → β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, max ec_u_1 ec_u_2} (Option.{ec_u_2} α) (fun (a : Option.{ec_u_2} α) ↦ β → (α → β) → β) (@OAI.NumberTheory.Transcendence.Effective.repOption.{ec_u_2} α inst) fun (x : Option.{ec_u_2} α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} β (fun (a : β) ↦ (α → β) → β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_2 + 1) ((max ec_u_1 ec_u_2) + 1), max ec_u_1 ec_u_2} (α → β) (fun (a : α → β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, max ec_u_1 ec_u_2} α (fun (a : α) ↦ β) inst fun (x : α) ↦ inst_1) fun (x : α → β) ↦ inst_1) (@Option.elim.{ec_u_2, (max ec_u_1 ec_u_2) + 1} α β)

@[reducible] noncomputable def ec33358_17396_1_21.{ec_u_1, ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (R : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (NonAssocSemiring.{ec_u_1} R) fun [inst : NonAssocSemiring.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (S : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (NonAssocSemiring.{max ec_u_1 ec_u_2} S) fun [inst_2 : NonAssocSemiring.{max ec_u_1 ec_u_2} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} S) fun [inst_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@RingHom.{ec_u_1, max ec_u_1 ec_u_2} R S inst inst_2) (@OAI.NumberTheory.Transcendence.Effective.repRingHom.{ec_u_1, max ec_u_1 ec_u_2} R S inst inst_2 inst_1 inst_3) fun (f : @RingHom.{ec_u_1, max ec_u_1 ec_u_2} R S inst inst_2) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (R → S) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, max ec_u_1 ec_u_2} R (fun (a : R) ↦ S) inst_1 fun (x : R) ↦ inst_3) (@DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@RingHom.{ec_u_1, max ec_u_1 ec_u_2} R S inst inst_2) R (fun (x : R) ↦ S) (@RingHom.instFunLike.{ec_u_1, max ec_u_1 ec_u_2} R S inst inst_2) f)

@[reducible] noncomputable def ec33358_17396_1_81.{ec_u_1, ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (R : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (CommSemiring.{ec_u_1} R) fun [inst : CommSemiring.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (A : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (Semiring.{max ec_u_1 ec_u_2} A) fun [inst_1 : Semiring.{max ec_u_1 ec_u_2} A] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@Algebra.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1) fun [inst_2 : @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} A) fun [inst_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} A] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (B : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (Semiring.{max ec_u_1 ec_u_2} B) fun [inst_4 : Semiring.{max ec_u_1 ec_u_2} B] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@Algebra.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4) fun [inst_5 : @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} B) fun [inst_6 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} B] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max ec_u_1 ec_u_2) + 1} ((f : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) → (g : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A inst inst_4 inst_1 inst_5 inst_2) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 f g) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 g f) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2) → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) (@OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) (fun (f : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) ↦ (g : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A inst inst_4 inst_1 inst_5 inst_2) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 f g) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 g f) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2) → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) (@OAI.NumberTheory.Transcendence.Effective.repAlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5 inst_3 inst_6) fun (x : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A inst inst_4 inst_1 inst_5 inst_2) (fun (g : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A inst inst_4 inst_1 inst_5 inst_2) ↦ @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 x g) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 g x) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2) → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) (@OAI.NumberTheory.Transcendence.Effective.repAlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A inst inst_4 inst_1 inst_5 inst_2 inst_6 inst_3) fun (x_1 : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A inst inst_4 inst_1 inst_5 inst_2) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{0, max ec_u_1 ec_u_2} (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 x x_1) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5)) (fun (h₁ : @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 x x_1) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5)) ↦ @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 x_1 x) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2) → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) (OAI.NumberTheory.Transcendence.Effective.repProof (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 x x_1) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5))) fun (x_2 : @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 x x_1) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{0, max ec_u_1 ec_u_2} (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 x_1 x) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2)) (fun (h₂ : @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 x_1 x) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2)) ↦ @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) (OAI.NumberTheory.Transcendence.Effective.repProof (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 x_1 x) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2))) fun (x : @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 x_1 x) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.repAlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5 inst_3 inst_6) (@AlgEquiv.ofAlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5)

@[reducible] noncomputable def ec33358_17396_1_98.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, ec_u_1} R R h (@CommSemiring.toSemiring.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Algebra.id.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_99.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} σ h

@[reducible] noncomputable def ec33358_17396_1_100.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_101.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.commSemiring.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_102.{ec_u_2, ec_u_1} :
    (σ : Type ec_u_2) → {β : Option.{ec_u_2} σ → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (Option.{ec_u_2} σ) → ((x : Option.{ec_u_2} σ) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_2 + 1) ((max ec_u_1 ec_u_2) + 1)} ((x : Option.{ec_u_2} σ) → β x) :=
  fun (σ : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, max ec_u_1 ec_u_2} (Option.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_17396_1_103.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (Option.{ec_u_2} σ) :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.repOption.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_17396_1_105.{ec_u_2} :
    (σ : Type ec_u_2) → Add.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat ec33358_17396_1_0))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAdd.{ec_u_2, 0} σ Nat ec33358_17396_1_0

@[reducible] noncomputable def ec33358_17396_1_107.{ec_u_2} :
    (σ : Type ec_u_2) → AddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_17396_1_108.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.X.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_17396_1_109.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Option.{ec_u_2} σ → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.X.{ec_u_1, ec_u_2} R (Option.{ec_u_2} σ) h

@[reducible] noncomputable def ec33358_17396_1_110.{ec_u_2} :
    (σ : Type ec_u_2) → AddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_17396_1_111.{ec_u_2} :
    (σ : Type ec_u_2) → Zero.{ec_u_2} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instZero.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2

@[reducible] noncomputable def ec33358_17396_1_112.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Semiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.semiring.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_17396_1_113.{ec_u_2} :
    (σ : Type ec_u_2) → {β : @Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2 → Type ec_u_2} → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) → ((x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} ((x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) → β x) :=
  fun (σ : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2)

@[reducible] noncomputable def ec33358_17396_1_114.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → NonAssocSemiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_17396_1_115.{ec_u_2} :
    (σ : Type ec_u_2) → Add.{ec_u_2} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat ec33358_17396_1_0))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAdd.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_0

@[reducible] noncomputable def ec33358_17396_1_116.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h)

@[reducible] noncomputable def ec33358_17396_1_117.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Semiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → NonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17396_1_118.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Mul.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → HMul.{ec_u_1, ec_u_1, ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @instHMul.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17396_1_119.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → One.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → OfNat.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (nat_lit 1) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @One.toOfNat1.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17396_1_120.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Option.{ec_u_2} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} (Option.{ec_u_2} σ) (ec33358_17396_1_103.{ec_u_2} σ h)

@[reducible] noncomputable def ec33358_17396_1_121.{ec_u_2} :
    (σ : Type ec_u_2) → Zero.{ec_u_2} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) → OfNat.{ec_u_2} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (nat_lit 0) :=
  fun (σ : Type ec_u_2) ↦ @Zero.toOfNat0.{ec_u_2} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2)

@[reducible] noncomputable def ec33358_17396_1_122.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → {β : @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) → Type ec_u_1} → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → ((x : @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} ((x : @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → β x) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17396_1_123.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (x : Nat) → OfNat.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) x → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OfNat.ofNat.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h)

@[reducible] noncomputable def ec33358_17396_1_125.{ec_u_2} :
    (σ : Type ec_u_2) → {β : @Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2 → Type ec_u_2} → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) → ((x : @Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} ((x : @Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) → β x) :=
  fun (σ : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, ec_u_2} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2)

@[reducible] noncomputable def ec33358_17396_1_127.{ec_u_2} :
    (σ : Type ec_u_2) → OfNat.{ec_u_2} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (nat_lit 0) → @Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2 :=
  fun (σ : Type ec_u_2) ↦ @OfNat.ofNat.{ec_u_2} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (nat_lit 0)

@[reducible] noncomputable def ec33358_17396_1_128.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OfNat.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (nat_lit 1) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @OfNat.ofNat.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (nat_lit 1)

@[reducible] noncomputable def ec33358_17396_1_129.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_109.{ec_u_1, ec_u_2} R σ h (@Option.none.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_17396_1_130.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Mul.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17396_1_131.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → {inst : Semiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h))} → @Algebra.{ec_u_1, ec_u_1} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) h inst → @RingHom.{ec_u_1, ec_u_1} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) inst) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Algebra.algebraMap.{ec_u_1, ec_u_1} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) h

@[reducible] noncomputable def ec33358_17396_1_133.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Semiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_17396_1_134.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) ↦ ec33358_17396_1_109.{ec_u_1, ec_u_2} R σ h (@Option.some.{ec_u_2} σ i)

@[reducible] noncomputable def ec33358_17396_1_135.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, max ec_u_1 ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h))) (@AddMonoidAlgebra.nonAssocSemiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@Finsupp.instAddZeroClass.{ec_u_2, 0} σ Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.C.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) σ (ec33358_17396_1_101.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_17396_1_136.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, ec_u_1} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) h (@Polynomial.semiring.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.algebraOfAlgebra.{ec_u_1, ec_u_1} R R h (ec33358_17396_1_100.{ec_u_1} R h) (ec33358_17396_1_98.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_17396_1_137.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.X.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) σ (ec33358_17396_1_101.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_17396_1_138.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → One.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidWithOne.toOne.{ec_u_1} R (@AddCommMonoidWithOne.toAddMonoidWithOne.{ec_u_1} R (@NonAssocSemiring.toAddCommMonoidWithOne.{ec_u_1} R (ec33358_17396_1_114.{ec_u_1} R h)))

@[reducible] noncomputable def ec33358_17396_1_139.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h) → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_1 + 1) (ec_u_2 + 1)} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) → ((x : @AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{max (max (ec_u_1 + 1) (ec_u_2 + 1)) ((max ec_u_1 ec_u_2) + 1)} ((x : @AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_1 + 1) (ec_u_2 + 1), max ec_u_1 ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17396_1_140.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17396_1_141.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_117.{ec_u_1} R h (ec33358_17396_1_112.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_17396_1_143.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (inst : NonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (@RingHom.{ec_u_1, ec_u_1} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_114.{ec_u_1} R h) inst) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repRingHom.{ec_u_1, ec_u_1} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_114.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_17396_1_144.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (inst : Semiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h))) → (inst_1 : Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h)) → (inst_2 : @Algebra.{ec_u_1, ec_u_1} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) h inst) → (inst_3 : @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h inst_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{max ((max ec_u_1 ec_u_2) + 1) (ec_u_1 + 1)} (@AlgHom.{ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h inst inst_1 inst_2 inst_3) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repAlgHom.{ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h

@[reducible] noncomputable def ec33358_17396_1_145.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (@CommSemiring.toSemiring.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.commSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) h (@Finsupp.instAddCommMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddCommMonoid)

@[reducible] noncomputable def ec33358_17396_1_147.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_117.{ec_u_1} R h (ec33358_17396_1_133.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_17396_1_148.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h) (ec33358_17396_1_110.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_17396_1_149.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → HMul.{ec_u_1, ec_u_1, ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @HMul.hMul.{ec_u_1, ec_u_1, ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17396_1_150.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.commSemiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_101.{ec_u_1} R h) (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid)

@[reducible] noncomputable def ec33358_17396_1_152.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17396_1_145.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_153.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} R h_1 (@OfNat.ofNat.{ec_u_1} R (nat_lit 1) (@One.toOfNat1.{ec_u_1} R (ec33358_17396_1_138.{ec_u_1} R h)))

@[reducible] noncomputable def ec33358_17396_1_154.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h) (ec33358_17396_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) h (ec33358_17396_1_100.{ec_u_1} R h) (ec33358_17396_1_98.{ec_u_1} R h) (ec33358_17396_1_110.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_17396_1_156.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h) → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_1 + 1) (ec_u_2 + 1)} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) → ((x : @AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{max (max (ec_u_1 + 1) (ec_u_2 + 1)) ((max ec_u_1 ec_u_2) + 1)} ((x : @AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_1 + 1) (ec_u_2 + 1), max ec_u_1 ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17396_1_158.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.nonAssocSemiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h) (@Finsupp.instAddZeroClass.{ec_u_2, 0} σ Nat ec33358_17396_1_0)

@[reducible] noncomputable def ec33358_17396_1_159.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h) (ec33358_17396_1_107.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_17396_1_160.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17396_1_152.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_161.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Distrib.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @instDistribOfSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17396_1_152.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_163.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_164.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_150.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_166.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MulZeroClass.toZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@instMulZeroClassOfSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17396_1_152.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_17396_1_167.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Mul.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Distrib.toMul.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17396_1_161.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_169.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Distrib.toAdd.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17396_1_161.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_170.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (inst : Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h))) → (inst_1 : @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h)) → (inst_2 : @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h inst) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) inst inst_1 inst_2) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repAlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_172.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} (R → R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, ec_u_1} R (fun (r : R) ↦ R → R) h_1 fun (x : R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, ec_u_1} R (fun (s : R) ↦ R) h_1 fun (x : R) ↦ h_1) fun (r s : R) ↦ @HMul.hMul.{ec_u_1, ec_u_1, ec_u_1} R R R (@instHMul.{ec_u_1} R (ec33358_17396_1_130.{ec_u_1} R h)) r s

@[reducible] noncomputable def ec33358_17396_1_173.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h) (ec33358_17396_1_107.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) h (ec33358_17396_1_133.{ec_u_1} R h) (ec33358_17396_1_136.{ec_u_1} R h) (ec33358_17396_1_107.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_17396_1_174.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} (@RingHom.{ec_u_1, ec_u_1} R R (ec33358_17396_1_114.{ec_u_1} R h) (ec33358_17396_1_114.{ec_u_1} R h)) (@OAI.NumberTheory.Transcendence.Effective.repRingHom.{ec_u_1, ec_u_1} R R (ec33358_17396_1_114.{ec_u_1} R h) (ec33358_17396_1_114.{ec_u_1} R h) h_1 h_1) (@Algebra.algebraMap.{ec_u_1, ec_u_1} R R h (ec33358_17396_1_100.{ec_u_1} R h) (ec33358_17396_1_98.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17396_1_175.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_164.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_176.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Distrib.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @instDistribOfSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_164.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_177.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (inst : Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h)) → (inst_1 : @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h)) → (inst_2 : @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h inst) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) inst inst_1 inst_2) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repAlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_179.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → One.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidWithOne.toOne.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@AddCommMonoidWithOne.toAddMonoidWithOne.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@NonAssocSemiring.toAddCommMonoidWithOne.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17396_1_160.{ec_u_1, ec_u_2} R σ h)))

@[reducible] noncomputable def ec33358_17396_1_180.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_181.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_183.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h → @AlgHom.{ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@Polynomial.semiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (ec33358_17396_1_152.{ec_u_1, ec_u_2} R σ h) (@Polynomial.algebraOfAlgebra.{ec_u_1, ec_u_1} R R h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h)) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.aeval.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_152.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_185.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Distrib.toAdd.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_176.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_186.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MulZeroClass.toZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@instMulZeroClassOfSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_164.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_17396_1_188.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@Polynomial.semiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (ec33358_17396_1_152.{ec_u_1, ec_u_2} R σ h) (@Polynomial.algebraOfAlgebra.{ec_u_1, ec_u_1} R R h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h)) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_183.{ec_u_1, ec_u_2} R σ h (ec33358_17396_1_129.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_189.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17396_1_145.{ec_u_1, ec_u_2} R σ h)) (ec33358_17396_1_136.{ec_u_1} R h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) → (σ → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17396_1_145.{ec_u_1, ec_u_2} R σ h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_136.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.aevalTower.{ec_u_1, ec_u_2, ec_u_1, max ec_u_1 ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) σ (ec33358_17396_1_101.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_145.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_136.{ec_u_1} R h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_190.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (Option.{ec_u_2} σ → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_150.{ec_u_1, ec_u_2} R σ h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.aeval.{ec_u_1, max ec_u_1 ec_u_2, ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (Option.{ec_u_2} σ) h (ec33358_17396_1_150.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_193.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_199.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (σ → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17396_1_145.{ec_u_1, ec_u_2} R σ h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_136.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_189.{ec_u_1, ec_u_2} R σ h (ec33358_17396_1_188.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_201.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17396_1_145.{ec_u_1, ec_u_2} R σ h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_136.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_199.{ec_u_1, ec_u_2} R σ h (ec33358_17396_1_134.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_204.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@RingHom.{ec_u_1, max ec_u_1 ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_147.{ec_u_1} R h) (ec33358_17396_1_158.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (fun (x : @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@RingHom.instFunLike.{ec_u_1, max ec_u_1 ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_147.{ec_u_1} R h) (ec33358_17396_1_158.{ec_u_1, ec_u_2} R σ h)) (ec33358_17396_1_135.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_206.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @DFunLike.coe.{max (ec_u_2 + 1) (ec_u_1 + 1), ec_u_1 + 1, max (ec_u_2 + 1) (ec_u_1 + 1)} (@RingHom.{ec_u_1, max ec_u_1 ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_147.{ec_u_1} R h) (ec33358_17396_1_158.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (fun (x : @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@RingHom.instFunLike.{ec_u_1, max ec_u_2 ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_147.{ec_u_1} R h) (ec33358_17396_1_158.{ec_u_1, ec_u_2} R σ h)) (ec33358_17396_1_135.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_108.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_17396_1_207.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_214.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Option.{ec_u_2} σ → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (o : Option.{ec_u_2} σ) ↦ @Option.elim.{ec_u_2, max (ec_u_1 + 1) (ec_u_2 + 1)} σ (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) o (ec33358_17396_1_206.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_137.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_218.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_150.{ec_u_1, ec_u_2} R σ h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_190.{ec_u_1, ec_u_2} R σ h (ec33358_17396_1_214.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_226.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (g : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h)) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_218.{ec_u_1, ec_u_2} R σ h) g) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h)) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) g (ec33358_17396_1_218.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h)) → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AlgEquiv.ofAlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_218.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_227.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_218.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_229.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_218.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_201.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h)) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_201.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_218.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h)) → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_226.{ec_u_1, ec_u_2} R σ h (ec33358_17396_1_201.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_233.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h)) (ec33358_17396_1_207.{ec_u_1, ec_u_2} R σ h (ec33358_17396_1_201.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_218.{ec_u_1, ec_u_2} R σ h)) (ec33358_17396_1_180.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ OAI.NumberTheory.Transcendence.Effective.repProof (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h)) (ec33358_17396_1_207.{ec_u_1, ec_u_2} R σ h (ec33358_17396_1_201.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_218.{ec_u_1, ec_u_2} R σ h)) (ec33358_17396_1_180.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_17396_1_234.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h)) (ec33358_17396_1_227.{ec_u_1, ec_u_2} R σ h (ec33358_17396_1_201.{ec_u_1, ec_u_2} R σ h)) (ec33358_17396_1_193.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ OAI.NumberTheory.Transcendence.Effective.repProof (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h)) (ec33358_17396_1_227.{ec_u_1, ec_u_2} R σ h (ec33358_17396_1_201.{ec_u_1, ec_u_2} R σ h)) (ec33358_17396_1_193.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_17396_1_237.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (Option.{ec_u_2} σ) :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_17396_1_103.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_17396_1_238.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, ec_u_1} R R h (@CommSemiring.toSemiring.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_98.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_239.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_17396_1_99.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_17396_1_241.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, ec_u_1} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) h (@Polynomial.semiring.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_136.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_243.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Option.{ec_u_2} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_17396_1_120.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_17396_1_244.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_101.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_245 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_17396_1_246.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_100.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_247.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Semiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_112.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_248.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_147.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_249.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OfNat.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (nat_lit 1) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_128.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_251.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Semiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_133.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_253.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → HMul.{ec_u_1, ec_u_1, ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_149.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_254.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → One.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → OfNat.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (nat_lit 1) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_119.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_255.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_141.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_256.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_108.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_258.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Mul.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → HMul.{ec_u_1, ec_u_1, ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_118.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_259.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h) (ec33358_17396_1_107.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_260.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_227.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_262.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17396_1_174.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17396_1_264.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_193.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_265.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (x : Nat) → OfNat.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) x → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_123.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_266.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@Polynomial.semiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (ec33358_17396_1_152.{ec_u_1, ec_u_2} R σ h) (@Polynomial.algebraOfAlgebra.{ec_u_1, ec_u_1} R R h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h)) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_188.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_267.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Option.{ec_u_2} σ → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_109.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_269.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17396_1_145.{ec_u_1, ec_u_2} R σ h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_136.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_201.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_270.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_169.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_271.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_158.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_272.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h) (ec33358_17396_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_273.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Mul.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_167.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_274.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_152.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_275.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_180.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_276.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_204.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_278 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_17396_1_245 token)

@[reducible] noncomputable def ec33358_17396_1_280.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → One.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_179.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_282.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_283.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_137.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_285.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_185.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_286.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_287.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Option.{ec_u_2} σ → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_214.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_288.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h)) (ec33358_17396_1_227.{ec_u_1, ec_u_2} R σ h (ec33358_17396_1_201.{ec_u_1, ec_u_2} R σ h)) (ec33358_17396_1_193.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_234.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_289.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_159.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) (ec33358_17396_1_154.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_207.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_290.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17396_1_153.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17396_1_291.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, max ec_u_1 ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h))) (@AddMonoidAlgebra.nonAssocSemiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@Finsupp.instAddZeroClass.{ec_u_2, 0} σ Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_135.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_294.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17396_1_172.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17396_1_295.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_166.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_296.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_206.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_299.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (ec33358_17396_1_150.{ec_u_1, ec_u_2} R σ h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (ec33358_17396_1_173.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_218.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_300.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_134.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_303.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_186.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_347.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_282.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_348.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h) (ec33358_17396_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_272.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_349.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_286.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_350.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h) (ec33358_17396_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_272.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_351.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h) (ec33358_17396_1_107.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_259.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_352.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_282.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_353.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_286.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_354.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h) (ec33358_17396_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_272.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_355.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h) (ec33358_17396_1_107.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_259.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_356.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_282.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_357.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h) (ec33358_17396_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_354.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_358.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_356.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_359.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h) (ec33358_17396_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_354.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_360.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17396_1_2) (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_356.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_361.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_256.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_362.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_248.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_363.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_246.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_364.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → One.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → OfNat.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (nat_lit 1) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_254.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_365.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_244.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_366.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OfNat.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (nat_lit 1) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_249.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_367.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17396_1_290.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17396_1_369.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_283.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_371.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_276.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_372.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_271.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_373.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Option.{ec_u_2} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : Option.{ec_u_2} σ) ↦ ec33358_17396_1_243.{ec_u_2} σ h x

@[reducible] noncomputable def ec33358_17396_1_374.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, max ec_u_1 ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h))) (@AddMonoidAlgebra.nonAssocSemiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@Finsupp.instAddZeroClass.{ec_u_2, 0} σ Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_291.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_375.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_296.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_383.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Option.{ec_u_2} σ → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_363.{ec_u_1} R h)) (ec33358_17396_1_365.{ec_u_1} R h) → (σ → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_363.{ec_u_1} R h)) (ec33358_17396_1_365.{ec_u_1} R h)) → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_363.{ec_u_1} R h)) (ec33358_17396_1_365.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (x : Option.{ec_u_2} σ) ↦ @Option.elim.{ec_u_2, (max ec_u_1 ec_u_2) + 1} σ (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_363.{ec_u_1} R h)) (ec33358_17396_1_365.{ec_u_1} R h)) x

@[reducible] noncomputable def ec33358_17396_1_384.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Option.{ec_u_2} σ → (σ → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_363.{ec_u_1} R h)) (ec33358_17396_1_365.{ec_u_1} R h)) → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_363.{ec_u_1} R h)) (ec33358_17396_1_365.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (x : Option.{ec_u_2} σ) ↦ ec33358_17396_1_383.{ec_u_1, ec_u_2} R σ h x (ec33358_17396_1_375.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17396_1_385.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → One.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) → OfNat.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (nat_lit 1) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_364.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_386.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_362.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_387 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_17396_1_278 token token_1

@[reducible] noncomputable def ec33358_17396_1_388.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_365.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_389.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_363.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_390.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OfNat.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (nat_lit 1) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_366.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_391.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_361.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17396_1_395.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17396_1_2) (ec33358_17396_1_133.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_372.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_396.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17396_1_367.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17396_1_398.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, max ec_u_1 ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h))) (@AddMonoidAlgebra.nonAssocSemiring.{ec_u_1, ec_u_2} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h)) (@Finsupp.instAddZeroClass.{ec_u_2, 0} σ Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_374.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_399.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_371.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_400.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_100.{ec_u_1} R h)) (ec33358_17396_1_101.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17396_1_369.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17396_1_401.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Option.{ec_u_2} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : Option.{ec_u_2} σ) ↦ ec33358_17396_1_373.{ec_u_2} σ h x

@[reducible] noncomputable def ec33358_17396_1_403.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Option.{ec_u_2} σ → (σ → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_363.{ec_u_1} R h)) (ec33358_17396_1_365.{ec_u_1} R h)) → @MvPolynomial.{ec_u_2, ec_u_1} σ (@Polynomial.{ec_u_1} R (ec33358_17396_1_363.{ec_u_1} R h)) (ec33358_17396_1_365.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (x : Option.{ec_u_2} σ) ↦ ec33358_17396_1_384.{ec_u_1, ec_u_2} R σ h x

@[reducible] noncomputable def ec33358_17396_1_410.{ec_u_2} :
    (σ : Type ec_u_2) → σ → Option.{ec_u_2} σ :=
  fun (σ : Type ec_u_2) (x : σ) ↦ @Option.some.{ec_u_2} σ x

@[reducible] noncomputable def ec33358_17396_1_411.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17396_1_290.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17396_1_412.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : σ) ↦ ec33358_17396_1_239.{ec_u_2} σ h x

@[reducible] noncomputable def ec33358_17396_1_413.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : σ) ↦ ec33358_17396_1_243.{ec_u_2} σ h (ec33358_17396_1_410.{ec_u_2} σ x)

@[reducible] noncomputable def ec33358_17396_1_415 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_17396_1_278 token token_1

@[reducible] noncomputable def ec33358_17396_1_416.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : σ) ↦ ec33358_17396_1_412.{ec_u_2} σ h x

@[reducible] noncomputable def ec33358_17396_1_417.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_17396_1_411.{ec_u_1} R h h_1

@[reducible] noncomputable def ec33358_17396_1_419.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : σ) ↦ ec33358_17396_1_413.{ec_u_2} σ h x

end OAI.NumberTheory.Transcendence.Effective.Mv
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_External
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External codes: coverage and elementary algorithms

This includes the basic algorithms not requiring real decision. E.g.,
decoding a polynomial needs semiring operations on its coefficient type;
encoding doesn't (sparse representation).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Function

def encodeRat (q : ℚ) : RatCode := (q.num, q.den)

@[simp] theorem decodeRat_encodeRat (q : ℚ) : decodeRat (encodeRat q) = q := Rat.num_div_den q

/-! ## Multivariate polynomials -/

open MvPolynomial

@[reducible] noncomputable def ec23517_7827_1_0 :
    Type → Type :=
  Prod.{0, 0} (List.{0} Nat)

@[reducible] noncomputable def ec23517_7827_1_1 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec23517_7827_1_2 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec23517_7827_1_3 :
    {β : Type} → Prod.{0, 0} (List.{0} Nat) β → List.{0} Nat :=
  @Prod.fst.{0, 0} (List.{0} Nat)

@[reducible] noncomputable def ec23517_7827_1_4 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.second (OAI.NumberTheory.Transcendence.Effective.EProg.second OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec23517_7827_1_5 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec23517_7827_1_6 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} Nat) :=
  @OAI.NumberTheory.Transcendence.Effective.repList.{0} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec23517_7827_1_7 :
    {β : Type} → [OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} Nat)] → [OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) β) :=
  @OAI.NumberTheory.Transcendence.Effective.repProd.{0, 0} (List.{0} Nat)

@[reducible] noncomputable def ec23517_7827_1_8 :
    {β : Type} → Prod.{0, 0} (List.{0} Nat) β → β :=
  @Prod.snd.{0, 0} (List.{0} Nat)

@[reducible] noncomputable def ec23517_7827_1_9 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec23517_7827_1_10 :
    Prop → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Prop OAI.NumberTheory.Transcendence.Effective.repProp

@[reducible] noncomputable def ec23517_7827_1_11 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.first (OAI.NumberTheory.Transcendence.Effective.EProg.second OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec23517_7827_1_12 :
    Nat → Nat → Prop :=
  @LT.lt.{0} Nat instLTNat

@[reducible] noncomputable def ec23517_7827_1_13 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec23517_7827_1_11

@[reducible] noncomputable def ec23517_7827_1_14 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec23517_7827_1_4

@[reducible] noncomputable def ec23517_7827_1_15 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec23517_7827_1_14

@[reducible] noncomputable def ec23517_7827_1_16 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec23517_7827_1_13

@[reducible] noncomputable def ec23517_7827_1_17 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec23517_7827_1_16

@[reducible] noncomputable def ec23517_7827_1_18 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec23517_7827_1_15

@[reducible] noncomputable def ec23517_7827_1_19 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Nat → Prop) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp

@[reducible] noncomputable def ec23517_7827_1_20 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec23517_7827_1_17

@[reducible] noncomputable def ec23517_7827_1_21 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ ec23517_7827_1_19) fun (x y : Nat) ↦ ec23517_7827_1_12 x y

@[reducible] noncomputable def ec23517_7827_1_22 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23517_7827_1_21 OAI.NumberTheory.Transcendence.Effective.eff_nat_lt

@[reducible] noncomputable def ec23517_7827_1_23 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_7827_1_22 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec23517_7827_1_24 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_7827_1_23 (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec23517_7827_1_25 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Prod.{0, 0} α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Prod.{0, 0} α β) (fun (self : Prod.{0, 0} α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd.{0, 0} α β inst inst_1) fun (x : Prod.{0, 0} α β) ↦ inst_1) (@Prod.snd.{0, 0} α β)

@[reducible] noncomputable def ec23517_7827_1_26 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Prod.{0, 0} α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Prod.{0, 0} α β) (fun (self : Prod.{0, 0} α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd.{0, 0} α β inst inst_1) fun (x : Prod.{0, 0} α β) ↦ inst) (@Prod.fst.{0, 0} α β)

@[reducible] noncomputable def ec23517_7827_1_36 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Nat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} ((val : Nat) → ec23517_7827_1_12 val n → Fin n) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (val : Nat) ↦ ec23517_7827_1_12 val n → Fin n) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{0, 0} (ec23517_7827_1_12 x n) (fun (isLt : ec23517_7827_1_12 x n) ↦ Fin n) (OAI.NumberTheory.Transcendence.Effective.repProof (ec23517_7827_1_12 x n)) fun (x : ec23517_7827_1_12 x n) ↦ OAI.NumberTheory.Transcendence.Effective.repFin n) (@Fin.mk n)

@[reducible] noncomputable def ec23517_7827_1_37 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23517_7827_1_36 OAI.NumberTheory.Transcendence.Effective.can_fin_mk

@[reducible] noncomputable def ec23517_7827_1_38 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_7827_1_37 (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec23517_7827_1_39 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_7827_1_38 OAI.NumberTheory.Transcendence.Effective.EProg.dummy

@[reducible] noncomputable def ec23517_7827_1_40.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (β : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} ((α → β) → List.{0} α → List.{u_1} β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} (α → β) (fun (f : α → β) ↦ List.{0} α → List.{u_1} β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, u_1} α (fun (a : α) ↦ β) inst fun (x : α) ↦ inst_1) fun (x : α → β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, u_1} (List.{0} α) (fun (l : List.{0} α) ↦ List.{u_1} β) (@OAI.NumberTheory.Transcendence.Effective.repList.{0} α inst) fun (x : List.{0} α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList.{u_1} β inst_1) (@List.map.{0, u_1} α β)

@[reducible] noncomputable def ec23517_7827_1_48.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (R : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (NonAssocSemiring.{u_1} R) fun [inst : NonAssocSemiring.{u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (S : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (NonAssocSemiring.{u_1} S) fun [inst_2 : NonAssocSemiring.{u_1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} S) fun [inst_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{u_1 + 1} (@RingHom.{u_1, u_1} R S inst inst_2) (@OAI.NumberTheory.Transcendence.Effective.repRingHom.{u_1, u_1} R S inst inst_2 inst_1 inst_3) fun (f : @RingHom.{u_1, u_1} R S inst inst_2) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (R → S) (@OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} R (fun (a : R) ↦ S) inst_1 fun (x : R) ↦ inst_3) (@DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} (@RingHom.{u_1, u_1} R S inst inst_2) R (fun (x : R) ↦ S) (@RingHom.instFunLike.{u_1, u_1} R S inst inst_2) f)

@[reducible] noncomputable def ec23517_7827_1_56.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 2} (Type u_1) fun (α : Type u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec23517_7827_1_10 p) (@OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} ((p → α) → (Not p → α) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} (p → α) (fun (x : p → α) ↦ (Not p → α) → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{0, u_1} p (fun (a : p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof p) fun (x : p) ↦ inst) fun (x : p → α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} (Not p → α) (fun (y : Not p → α) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{0, u_1} (Not p) (fun (a : Not p) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (Not p)) fun (x : Not p) ↦ inst) fun (x : Not p → α) ↦ inst) fun (x : p → α) (y : Not p → α) ↦ @dite.{u_1 + 1} α p inst_1 (fun (h : p) ↦ x h) fun (h : Not p) ↦ y h)

@[reducible] noncomputable def ec23517_7827_1_58.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec23517_7827_1_56.{u_1} OAI.NumberTheory.Transcendence.Effective.can_dite.{u_1}

@[reducible] noncomputable def ec23517_7827_1_62.{u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec23517_7827_1_58.{u_1} ec23517_7827_1_24

@[reducible] noncomputable def ec23517_7827_1_107.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} R inst

@[reducible] noncomputable def ec23517_7827_1_108.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ @CommSemiring.toSemiring.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_109.{u_1} :
    (α : Type) → {β : Type u_1} → (ec23517_7827_1_0 α → β) → List.{0} (ec23517_7827_1_0 α) → List.{u_1} β :=
  fun (α : Type) ↦ @List.map.{0, u_1} (ec23517_7827_1_0 α)

@[reducible] noncomputable def ec23517_7827_1_110 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @ec23517_7827_1_7 α ec23517_7827_1_6 inst

@[reducible] noncomputable def ec23517_7827_1_111.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Distrib.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ @instDistribOfSemiring.{u_1} R (ec23517_7827_1_108.{u_1} R inst)

@[reducible] noncomputable def ec23517_7827_1_112.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → NonAssocSemiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ @Semiring.toNonAssocSemiring.{u_1} R (ec23517_7827_1_108.{u_1} R inst)

@[reducible] noncomputable def ec23517_7827_1_113.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Add.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ @Distrib.toAdd.{u_1} R (ec23517_7827_1_111.{u_1} R inst)

@[reducible] noncomputable def ec23517_7827_1_114.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (α → R) :=
  fun (α : Type) (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, u_1} α (fun (a : α) ↦ R) inst fun (x : α) ↦ inst_1

@[reducible] noncomputable def ec23517_7827_1_115.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Mul.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ @Distrib.toMul.{u_1} R (ec23517_7827_1_111.{u_1} R inst)

@[reducible] noncomputable def ec23517_7827_1_116 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_7827_1_0 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (ec23517_7827_1_0 α) (ec23517_7827_1_110 α inst)

@[reducible] noncomputable def ec23517_7827_1_117 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} (ec23517_7827_1_0 α)) :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList.{0} (ec23517_7827_1_0 α) (ec23517_7827_1_110 α inst)

@[reducible] noncomputable def ec23517_7827_1_118.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ @MulZeroClass.toZero.{u_1} R (@instMulZeroClassOfSemiring.{u_1} R (ec23517_7827_1_108.{u_1} R inst))

@[reducible] noncomputable def ec23517_7827_1_119.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (α → R) (ec23517_7827_1_114.{u_1} α R inst inst_1)

@[reducible] noncomputable def ec23517_7827_1_120 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (OAI.NumberTheory.Transcendence.Effective.PolyCode α) (ec23517_7827_1_117 α inst)

@[reducible] noncomputable def ec23517_7827_1_121.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → One.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ @AddMonoidWithOne.toOne.{u_1} R (@AddCommMonoidWithOne.toAddMonoidWithOne.{u_1} R (@NonAssocSemiring.toAddCommMonoidWithOne.{u_1} R (ec23517_7827_1_112.{u_1} R inst)))

@[reducible] noncomputable def ec23517_7827_1_123.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_107.{u_1} R inst_1 (@OfNat.ofNat.{u_1} R (nat_lit 1) (@One.toOfNat1.{u_1} R (ec23517_7827_1_121.{u_1} R inst)))

@[reducible] noncomputable def ec23517_7827_1_127.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (R → R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} R (fun (x : R) ↦ R → R) inst_1 fun (x : R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} R (fun (y : R) ↦ R) inst_1 fun (x : R) ↦ inst_1) fun (x y : R) ↦ @HMul.hMul.{u_1, u_1, u_1} R R R (@instHMul.{u_1} R (ec23517_7827_1_115.{u_1} R inst)) x y

@[reducible] noncomputable def ec23517_7827_1_129 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec23517_7827_1_130 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_7827_1_110 α inst

@[reducible] noncomputable def ec23517_7827_1_131 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_7827_1_0 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_7827_1_116 α inst

@[reducible] noncomputable def ec23517_7827_1_132.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → NonAssocSemiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_112.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_133 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} (ec23517_7827_1_0 α)) :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_7827_1_117 α inst

@[reducible] noncomputable def ec23517_7827_1_134.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_108.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_135 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_7827_1_120 α inst

@[reducible] noncomputable def ec23517_7827_1_136 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23517_7827_1_129 token)

@[reducible] noncomputable def ec23517_7827_1_138.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_123.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_141.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_127.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_142.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (x : α → R) ↦ ec23517_7827_1_119.{u_1} α R inst inst_1 x

@[reducible] noncomputable def ec23517_7827_1_145.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_134.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_146.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → NonAssocSemiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_132.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_147 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_7827_1_135 α inst

@[reducible] noncomputable def ec23517_7827_1_148 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_136 token token_1

@[reducible] noncomputable def ec23517_7827_1_149 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} (ec23517_7827_1_0 α)) :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_7827_1_133 α inst

@[reducible] noncomputable def ec23517_7827_1_150 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Prod.{0, 0} (List.{0} Nat) α) :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_7827_1_130 α inst

@[reducible] noncomputable def ec23517_7827_1_152 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_7827_1_0 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_7827_1_131 α inst

@[reducible] noncomputable def ec23517_7827_1_153 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23517_7827_1_148 token token_1)

@[reducible] noncomputable def ec23517_7827_1_154.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_138.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_156.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_141.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_157 :
    (x : Nat) → Zero.{0} (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) :=
  fun (x : Nat) ↦ @Finsupp.instZero.{0, 0} (Fin x) Nat ec23517_7827_1_2

@[reducible] noncomputable def ec23517_7827_1_159 :
    (x : Nat) → Add.{0} (@Finsupp.{0, 0} (Fin x) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat ec23517_7827_1_9))) :=
  fun (x : Nat) ↦ @Finsupp.instAdd.{0, 0} (Fin x) Nat ec23517_7827_1_9

@[reducible] noncomputable def ec23517_7827_1_160.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → @RingHom.{u_1, u_1} R (@MvPolynomial.{0, u_1} (Fin x) R inst) (@Semiring.toNonAssocSemiring.{u_1} R (@CommSemiring.toSemiring.{u_1} R inst)) (@AddMonoidAlgebra.nonAssocSemiring.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{u_1} R inst) (@Finsupp.instAddZeroClass.{0, 0} (Fin x) Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @MvPolynomial.C.{u_1, 0} R (Fin x) inst

@[reducible] noncomputable def ec23517_7827_1_161.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Fin x → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @MvPolynomial.X.{u_1, 0} R (Fin x) inst

@[reducible] noncomputable def ec23517_7827_1_162 :
    (x : Nat) → {β : @Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2 → Type} → [OAI.NumberTheory.Transcendence.Effective.ERep.{1} (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2)] → [(x : @Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (β x)] → OAI.NumberTheory.Transcendence.Effective.ERep.{1} ((x : @Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) → β x) :=
  fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2)

@[reducible] noncomputable def ec23517_7827_1_163.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → {β : @MvPolynomial.{0, u_1} (Fin x) R inst → Type u_1} → [OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@MvPolynomial.{0, u_1} (Fin x) R inst)] → [(x : @MvPolynomial.{0, u_1} (Fin x) R inst) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (β x)] → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} ((x : @MvPolynomial.{0, u_1} (Fin x) R inst) → β x) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst)

@[reducible] noncomputable def ec23517_7827_1_164.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (x : α → R) ↦ ec23517_7827_1_142.{u_1} α R inst inst_1 x

@[reducible] noncomputable def ec23517_7827_1_165.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → [OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@MvPolynomial.{0, u_1} (Fin x) R inst)] → @MvPolynomial.{0, u_1} (Fin x) R inst → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (@MvPolynomial.{0, u_1} (Fin x) R inst)

@[reducible] noncomputable def ec23517_7827_1_167.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → (c : Prop) → [h : Decidable c] → (c → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → (Not c → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @dite.{u_1 + 1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst))

@[reducible] noncomputable def ec23517_7827_1_168.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → {β : @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) → Type u_1} → [OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst))] → [(x : @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (β x)] → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} ((x : @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → β x) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{u_1 + 1, u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst))

@[reducible] noncomputable def ec23517_7827_1_169.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Nat → R → Type u_1 :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) (a : R) ↦ @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)

@[reducible] noncomputable def ec23517_7827_1_171.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Mul.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @AddMonoidAlgebra.instMul.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) (ec23517_7827_1_159 x)

@[reducible] noncomputable def ec23517_7827_1_172.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → One.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @AddMonoidAlgebra.zero.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) (ec23517_7827_1_157 x)

@[reducible] noncomputable def ec23517_7827_1_173.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Semiring.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @AddMonoidAlgebra.semiring.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) (@Finsupp.instAddMonoid.{0, 0} (Fin x) Nat Nat.instAddMonoid)

@[reducible] noncomputable def ec23517_7827_1_174.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → NonAssocSemiring.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @AddMonoidAlgebra.nonAssocSemiring.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) (@Finsupp.instAddZeroClass.{0, 0} (Fin x) Nat ec23517_7827_1_9)

@[reducible] noncomputable def ec23517_7827_1_178.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Add.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @Distrib.toAdd.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) (@instDistribOfSemiring.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) (ec23517_7827_1_173.{u_1} R inst x))

@[reducible] noncomputable def ec23517_7827_1_179.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Zero.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @MulZeroClass.toZero.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) (@instMulZeroClassOfSemiring.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) (ec23517_7827_1_173.{u_1} R inst x))

@[reducible] noncomputable def ec23517_7827_1_182.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @List.prod.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) (ec23517_7827_1_171.{u_1} R inst x) (ec23517_7827_1_172.{u_1} R inst x)

@[reducible] noncomputable def ec23517_7827_1_183.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @OfNat.ofNat.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) (nat_lit 0) (@Zero.toOfNat0.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) (ec23517_7827_1_179.{u_1} R inst x))

@[reducible] noncomputable def ec23517_7827_1_184.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @List.prod.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) (ec23517_7827_1_171.{u_1} R inst x) (ec23517_7827_1_172.{u_1} R inst x)

@[reducible] noncomputable def ec23517_7827_1_186.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @HMul.hMul.{u_1, u_1, u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) (@instHMul.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) (ec23517_7827_1_171.{u_1} R inst x))

@[reducible] noncomputable def ec23517_7827_1_187.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @List.sum.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) (ec23517_7827_1_178.{u_1} R inst x) (ec23517_7827_1_179.{u_1} R inst x)

@[reducible] noncomputable def ec23517_7827_1_189.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → R → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} (@RingHom.{u_1, u_1} R (@MvPolynomial.{0, u_1} (Fin x) R inst) (ec23517_7827_1_146.{u_1} R inst) (ec23517_7827_1_174.{u_1} R inst x)) R (fun (x_1 : R) ↦ @MvPolynomial.{0, u_1} (Fin x) R inst) (@RingHom.instFunLike.{u_1, u_1} R (@MvPolynomial.{0, u_1} (Fin x) R inst) (ec23517_7827_1_146.{u_1} R inst) (ec23517_7827_1_174.{u_1} R inst x)) (ec23517_7827_1_160.{u_1} R inst x)

@[reducible] noncomputable def ec23517_7827_1_191.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Nat → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x i : Nat) ↦ @dite.{u_1 + 1} (@MvPolynomial.{0, u_1} (Fin x) R inst) (ec23517_7827_1_12 i x) (Nat.decLt i x) (fun (h : ec23517_7827_1_12 i x) ↦ ec23517_7827_1_161.{u_1} R inst x (@Fin.mk x i h)) fun (h : Not (ec23517_7827_1_12 i x)) ↦ ec23517_7827_1_183.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_192.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{0} Nat → List.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @List.map.{0, u_1} Nat (@MvPolynomial.{0, u_1} (Fin x) R inst) (ec23517_7827_1_191.{u_1} R inst x)

@[reducible] noncomputable def ec23517_7827_1_193.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → (a : R) → ec23517_7827_1_169.{u_1} R inst x a :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} (@RingHom.{u_1, u_1} R (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) (ec23517_7827_1_146.{u_1} R inst) (ec23517_7827_1_174.{u_1} R inst x)) R (ec23517_7827_1_169.{u_1} R inst x) (@RingHom.instFunLike.{u_1, u_1} R (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) (ec23517_7827_1_146.{u_1} R inst) (ec23517_7827_1_174.{u_1} R inst x)) (ec23517_7827_1_160.{u_1} R inst x)

@[reducible] noncomputable def ec23517_7827_1_196.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{0} Nat → List.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @List.map.{0, u_1} Nat (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) (ec23517_7827_1_191.{u_1} R inst x)

@[reducible] noncomputable def ec23517_7827_1_200.{u_1} :
    (α : Type) → (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (α → R) → (x : Nat) → ec23517_7827_1_0 α → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (α : Type) (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : α → R) (x_1 : Nat) (p : ec23517_7827_1_0 α) ↦ @HMul.hMul.{u_1, u_1, u_1} (@MvPolynomial.{0, u_1} (Fin x_1) R inst) (@MvPolynomial.{0, u_1} (Fin x_1) R inst) (@MvPolynomial.{0, u_1} (Fin x_1) R inst) (@instHMul.{u_1} (@MvPolynomial.{0, u_1} (Fin x_1) R inst) (ec23517_7827_1_171.{u_1} R inst x_1)) (ec23517_7827_1_189.{u_1} R inst x_1 (x (@ec23517_7827_1_8 α p))) (ec23517_7827_1_182.{u_1} R inst x_1 (ec23517_7827_1_192.{u_1} R inst x_1 (@ec23517_7827_1_3 α p)))

@[reducible] noncomputable def ec23517_7827_1_201.{u_1} :
    (α : Type) → (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (α → R) → (x : Nat) → List.{0} (ec23517_7827_1_0 α) → List.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) :=
  fun (α : Type) (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : α → R) (x_1 : Nat) ↦ @ec23517_7827_1_109.{u_1} α (@MvPolynomial.{0, u_1} (Fin x_1) R inst) (ec23517_7827_1_200.{u_1} α R inst x x_1)

@[reducible] noncomputable def ec23517_7827_1_205 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_7827_1_0 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_7827_1_152 α inst

@[reducible] noncomputable def ec23517_7827_1_206 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} (ec23517_7827_1_0 α)) :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_7827_1_149 α inst

@[reducible] noncomputable def ec23517_7827_1_207.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_145.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_208.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Add.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_178.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_209.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → R → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_189.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_210.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_184.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_211.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Mul.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_171.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_212 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.PolyCode α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (x : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_7827_1_147 α inst x

@[reducible] noncomputable def ec23517_7827_1_213.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → {β : @MvPolynomial.{0, u_1} (Fin x) R inst → Type u_1} → [OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@MvPolynomial.{0, u_1} (Fin x) R inst)] → [(x : @MvPolynomial.{0, u_1} (Fin x) R inst) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (β x)] → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} ((x : @MvPolynomial.{0, u_1} (Fin x) R inst) → β x) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @ec23517_7827_1_163.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_214.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → (c : Prop) → [h : Decidable c] → (c → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → (Not c → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_167.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_215.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_154.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_216.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_156.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_217 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_153 token token_1 token_2

@[reducible] noncomputable def ec23517_7827_1_218.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{0} Nat → List.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_196.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_219.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Fin x → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_161.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_220.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{0} Nat → List.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_192.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_221.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_182.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_223.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → (a : R) → ec23517_7827_1_169.{u_1} R inst x a :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_193.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_224.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_187.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_225.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_183.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_226.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_186.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_243 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23517_7827_1_217 token token_1 token_2)

@[reducible] noncomputable def ec23517_7827_1_245.{u_1} :
    (α : Type) → (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (α → R) → (x : Nat) → List.{0} (ec23517_7827_1_0 α) → List.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) :=
  fun (α : Type) (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : α → R) (x_1 : Nat) ↦ ec23517_7827_1_201.{u_1} α R inst x x_1

@[reducible] noncomputable def ec23517_7827_1_246.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (x : α → R) ↦ ec23517_7827_1_164.{u_1} α R inst inst_1 x

@[reducible] noncomputable def ec23517_7827_1_247.{u_1} :
    (α : Type) → (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (α → R) → (x : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → List.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) :=
  fun (α : Type) (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : α → R) (x_1 : Nat) (x_2 : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_7827_1_245.{u_1} α R inst x x_1 x_2

@[reducible] noncomputable def ec23517_7827_1_249.{u_1} :
    (α : Type) → (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (α → R) → (x : Nat) → OAI.NumberTheory.Transcendence.Effective.PolyCode α → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (α : Type) (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : α → R) (x_1 : Nat) (x_2 : OAI.NumberTheory.Transcendence.Effective.PolyCode α) ↦ ec23517_7827_1_224.{u_1} R inst x_1 (ec23517_7827_1_247.{u_1} α R inst x x_1 x_2)

@[reducible] noncomputable def ec23517_7827_1_254 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (List.{0} (ec23517_7827_1_0 α)) :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_7827_1_206 α inst

@[reducible] noncomputable def ec23517_7827_1_255.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_207.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_256 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_7827_1_0 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) ↦ ec23517_7827_1_205 α inst

@[reducible] noncomputable def ec23517_7827_1_257.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_216.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_258.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → (c : Prop) → [h : Decidable c] → (c → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → (Not c → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_214.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_259.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_215.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_260.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{0} Nat → List.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_220.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_261.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_226.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_263.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_225.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_264 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_243 token token_1 token_2

@[reducible] noncomputable def ec23517_7827_1_265.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → {β : @MvPolynomial.{0, u_1} (Fin x) R inst → Type u_1} → [OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@MvPolynomial.{0, u_1} (Fin x) R inst)] → [(x : @MvPolynomial.{0, u_1} (Fin x) R inst) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (β x)] → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} ((x : @MvPolynomial.{0, u_1} (Fin x) R inst) → β x) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ @ec23517_7827_1_213.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_266.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Add.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_208.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_268.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_221.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_269.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Mul.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_211.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_270 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_217 token token_1 token_2

@[reducible] noncomputable def ec23517_7827_1_271.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Fin x → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_219.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_272.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → R → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_209.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_273.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{0} Nat → List.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_218.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_275.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_210.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_276.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → (a : R) → ec23517_7827_1_169.{u_1} R inst x a :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_223.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_287 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_264 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_7827_1_295.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (x : α → R) ↦ ec23517_7827_1_246.{u_1} α R inst inst_1 x

@[reducible] noncomputable def ec23517_7827_1_301 :
    (α : Type) → ec23517_7827_1_0 α → List.{0} Nat :=
  fun (α : Type) (x : ec23517_7827_1_0 α) ↦ @ec23517_7827_1_3 α x

@[reducible] noncomputable def ec23517_7827_1_302 :
    (α : Type) → ec23517_7827_1_0 α → α :=
  fun (α : Type) (x : ec23517_7827_1_0 α) ↦ @ec23517_7827_1_8 α x

@[reducible] noncomputable def ec23517_7827_1_303.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_255.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_305.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Mul.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_269.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_306.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Fin x → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_271.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_307.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → (c : Prop) → [h : Decidable c] → (c → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → (Not c → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_258.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_308.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_257.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_309.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_259.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_310 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_264 token token_1 token_2

@[reducible] noncomputable def ec23517_7827_1_311 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_7827_1_0 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (x : ec23517_7827_1_0 α) ↦ ec23517_7827_1_256 α inst x

@[reducible] noncomputable def ec23517_7827_1_312 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_270 token token_1 token_2

@[reducible] noncomputable def ec23517_7827_1_314.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → (a : R) → ec23517_7827_1_169.{u_1} R inst x a :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_276.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_316.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_275.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_317.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_263.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_318.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{0} Nat → List.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_273.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_319.{u_1} :
    (α : Type) → (R : Type u_1) → (α → R) → ec23517_7827_1_0 α → R :=
  fun (α : Type) (R : Type u_1) (x : α → R) (x_1 : ec23517_7827_1_0 α) ↦ x (ec23517_7827_1_302 α x_1)

@[reducible] noncomputable def ec23517_7827_1_332.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (x : α → R) ↦ ec23517_7827_1_295.{u_1} α R inst inst_1 x

@[reducible] noncomputable def ec23517_7827_1_333 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_7827_1_0 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (x : ec23517_7827_1_0 α) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} α inst (ec23517_7827_1_302 α x)

@[reducible] noncomputable def ec23517_7827_1_334.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → ec23517_7827_1_0 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (x : α → R) (x_1 : ec23517_7827_1_0 α) ↦ ec23517_7827_1_107.{u_1} R inst (ec23517_7827_1_319.{u_1} α R x x_1)

@[reducible] noncomputable def ec23517_7827_1_335 :
    (α : Type) → ec23517_7827_1_0 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (x : ec23517_7827_1_0 α) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (List.{0} Nat) ec23517_7827_1_6 (ec23517_7827_1_301 α x)

@[reducible] noncomputable def ec23517_7827_1_336.{u_1} :
    (α : Type) → (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → ec23517_7827_1_0 α → List.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) :=
  fun (α : Type) (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) (x_1 : ec23517_7827_1_0 α) ↦ ec23517_7827_1_260.{u_1} R inst x (ec23517_7827_1_301 α x_1)

@[reducible] noncomputable def ec23517_7827_1_339.{u_1} :
    (α : Type) → (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (α → R) → (x : Nat) → ec23517_7827_1_0 α → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (α : Type) (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : α → R) (x_1 : Nat) (x_2 : ec23517_7827_1_0 α) ↦ ec23517_7827_1_272.{u_1} R inst x_1 (ec23517_7827_1_319.{u_1} α R x x_2)

@[reducible] noncomputable def ec23517_7827_1_340.{u_1} :
    (α : Type) → (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → ec23517_7827_1_0 α → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (α : Type) (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) (x_1 : ec23517_7827_1_0 α) ↦ ec23517_7827_1_268.{u_1} R inst x (ec23517_7827_1_336.{u_1} α R inst x x_1)

@[reducible] noncomputable def ec23517_7827_1_341.{u_1} :
    (α : Type) → (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (α → R) → (x : Nat) → ec23517_7827_1_0 α → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (α : Type) (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : α → R) (x_1 : Nat) (x_2 : ec23517_7827_1_0 α) ↦ ec23517_7827_1_261.{u_1} R inst x_1 (ec23517_7827_1_339.{u_1} α R inst x x_1 x_2)

@[reducible] noncomputable def ec23517_7827_1_342 :
    (α : Type) → ec23517_7827_1_0 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (x : ec23517_7827_1_0 α) ↦ ec23517_7827_1_335 α x

@[reducible] noncomputable def ec23517_7827_1_343 :
    (α : Type) → ec23517_7827_1_0 α → List.{0} Nat :=
  fun (α : Type) (x : ec23517_7827_1_0 α) ↦ ec23517_7827_1_301 α x

@[reducible] noncomputable def ec23517_7827_1_344.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_303.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_345 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_7827_1_0 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (x : ec23517_7827_1_0 α) ↦ ec23517_7827_1_333 α inst x

@[reducible] noncomputable def ec23517_7827_1_346.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → (c : Prop) → [h : Decidable c] → (c → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → (Not c → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_307.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_347 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_312 token token_1 token_2

@[reducible] noncomputable def ec23517_7827_1_348 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_310 token token_1 token_2

@[reducible] noncomputable def ec23517_7827_1_349.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → (a : R) → ec23517_7827_1_169.{u_1} R inst x a :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_314.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_351.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{0} Nat → List.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_318.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_352.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_317.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_353.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_309.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_354.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Fin x → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_306.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_355.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_308.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_356 :
    (α : Type) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → ec23517_7827_1_0 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (x : ec23517_7827_1_0 α) ↦ ec23517_7827_1_311 α inst x

@[reducible] noncomputable def ec23517_7827_1_357.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → List.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_316.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_361.{u_1} :
    (α : Type) → (R : Type u_1) → (α → R) → ec23517_7827_1_0 α → R :=
  fun (α : Type) (R : Type u_1) (x : α → R) (x_1 : ec23517_7827_1_0 α) ↦ ec23517_7827_1_319.{u_1} α R x x_1

@[reducible] noncomputable def ec23517_7827_1_362 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_348 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_7827_1_373.{u_1} :
    (α : Type) → (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → ec23517_7827_1_0 α → List.{u_1} (@MvPolynomial.{0, u_1} (Fin x) R inst) :=
  fun (α : Type) (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) (x_1 : ec23517_7827_1_0 α) ↦ ec23517_7827_1_336.{u_1} α R inst x x_1

@[reducible] noncomputable def ec23517_7827_1_375.{u_1} :
    (α : Type) → (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → ec23517_7827_1_0 α → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (α : Type) (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) (x_1 : ec23517_7827_1_0 α) ↦ ec23517_7827_1_340.{u_1} α R inst x x_1

@[reducible] noncomputable def ec23517_7827_1_376.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} α → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (x : α → R) ↦ ec23517_7827_1_332.{u_1} α R inst inst_1 x

@[reducible] noncomputable def ec23517_7827_1_377.{u_1} :
    (α : Type) → (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (α → R) → ec23517_7827_1_0 α → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (α : Type) (R : Type u_1) (inst : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (x : α → R) (x_1 : ec23517_7827_1_0 α) ↦ ec23517_7827_1_334.{u_1} α R inst x x_1

@[reducible] noncomputable def ec23517_7827_1_378.{u_1} :
    (α : Type) → (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (α → R) → (x : Nat) → ec23517_7827_1_0 α → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (α : Type) (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : α → R) (x_1 : Nat) (x_2 : ec23517_7827_1_0 α) ↦ ec23517_7827_1_341.{u_1} α R inst x x_1 x_2

@[reducible] noncomputable def ec23517_7827_1_379.{u_1} :
    (α : Type) → (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (α → R) → (x : Nat) → ec23517_7827_1_0 α → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (α : Type) (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : α → R) (x_1 : Nat) (x_2 : ec23517_7827_1_0 α) ↦ ec23517_7827_1_339.{u_1} α R inst x x_1 x_2

@[reducible] noncomputable def ec23517_7827_1_383.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_344.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_384 :
    (x x_1 : Nat) → Decidable (@LT.lt.{0} Nat instLTNat x_1 x) :=
  fun (x x_1 : Nat) ↦ Nat.decLt x_1 x

@[reducible] noncomputable def ec23517_7827_1_385 :
    (x x_1 : Nat) → @LT.lt.{0} Nat instLTNat x_1 x → Fin x :=
  fun (x x_1 : Nat) ↦ @Fin.mk x x_1

@[reducible] noncomputable def ec23517_7827_1_386 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_348 token token_1 token_2

@[reducible] noncomputable def ec23517_7827_1_387 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x x_1 : Nat) ↦ ec23517_7827_1_10 (ec23517_7827_1_12 x_1 x)

@[reducible] noncomputable def ec23517_7827_1_388 :
    (x x_1 : Nat) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (ec23517_7827_1_12 x_1 x) :=
  fun (x x_1 : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProof (ec23517_7827_1_12 x_1 x)

@[reducible] noncomputable def ec23517_7827_1_390.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_353.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_391.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_352.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_392.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Fin x → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_354.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_395 :
    (x x_1 : Nat) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (Not (ec23517_7827_1_12 x_1 x)) :=
  fun (x x_1 : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProof (Not (ec23517_7827_1_12 x_1 x))

@[reducible] noncomputable def ec23517_7827_1_396.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x x_1 : Nat) → Not (ec23517_7827_1_12 x_1 x) → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x x_1 : Nat) (h : Not (ec23517_7827_1_12 x_1 x)) ↦ ec23517_7827_1_391.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_397 :
    (x x_1 : Nat) → ec23517_7827_1_12 x_1 x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{0} (ec23517_7827_1_12 x_1 x) (ec23517_7827_1_388 x x_1)

@[reducible] noncomputable def ec23517_7827_1_398.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x x_1 : Nat) → (ec23517_7827_1_12 x_1 x → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → (Not (ec23517_7827_1_12 x_1 x) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x x_1 : Nat) ↦ @ec23517_7827_1_346.{u_1} R inst x (ec23517_7827_1_12 x_1 x) (ec23517_7827_1_384 x x_1)

@[reducible] noncomputable def ec23517_7827_1_399 :
    (x x_1 : Nat) → Not (ec23517_7827_1_12 x_1 x) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x x_1 : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{0} (Not (ec23517_7827_1_12 x_1 x)) (ec23517_7827_1_395 x x_1)

@[reducible] noncomputable def ec23517_7827_1_400.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x x_1 : Nat) → ec23517_7827_1_12 x_1 x → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x x_1 : Nat) (h : ec23517_7827_1_12 x_1 x) ↦ ec23517_7827_1_392.{u_1} R inst x (ec23517_7827_1_385 x x_1 h)

@[reducible] noncomputable def ec23517_7827_1_401.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x x_1 : Nat) → (Not (ec23517_7827_1_12 x_1 x) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x x_1 : Nat) ↦ ec23517_7827_1_398.{u_1} R inst x x_1 fun (h : ec23517_7827_1_12 x_1 x) ↦ ec23517_7827_1_400.{u_1} R inst x x_1 h

@[reducible] noncomputable def ec23517_7827_1_405.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_383.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_406 :
    (x x_1 : Nat) → ec23517_7827_1_12 x_1 x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x x_1 : Nat) ↦ ec23517_7827_1_397 x x_1

@[reducible] noncomputable def ec23517_7827_1_407 :
    (x x_1 : Nat) → Not (ec23517_7827_1_12 x_1 x) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x x_1 : Nat) ↦ ec23517_7827_1_399 x x_1

@[reducible] noncomputable def ec23517_7827_1_408 :
    (x x_1 : Nat) → @LT.lt.{0} Nat instLTNat x_1 x → Fin x :=
  fun (x x_1 : Nat) ↦ ec23517_7827_1_385 x x_1

@[reducible] noncomputable def ec23517_7827_1_409 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x x_1 : Nat) ↦ ec23517_7827_1_387 x x_1

@[reducible] noncomputable def ec23517_7827_1_410.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_390.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_411.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Fin x → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_392.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_412 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_386 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_7827_1_414.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x x_1 : Nat) → ec23517_7827_1_12 x_1 x → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x x_1 : Nat) ↦ ec23517_7827_1_400.{u_1} R inst x x_1

@[reducible] noncomputable def ec23517_7827_1_415.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x x_1 : Nat) → Not (ec23517_7827_1_12 x_1 x) → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x x_1 : Nat) ↦ ec23517_7827_1_396.{u_1} R inst x x_1

@[reducible] noncomputable def ec23517_7827_1_416.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x x_1 : Nat) → (Not (ec23517_7827_1_12 x_1 x) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst)) → @AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin x) Nat ec23517_7827_1_2) (ec23517_7827_1_145.{u_1} R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x x_1 : Nat) ↦ ec23517_7827_1_401.{u_1} R inst x x_1

@[reducible] noncomputable def ec23517_7827_1_422 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec23517_7827_1_412 token token_1 token_2 token_3)

@[reducible] noncomputable def ec23517_7827_1_425 :
    (x x_1 : Nat) → @LT.lt.{0} Nat instLTNat x_1 x → Fin x :=
  fun (x x_1 : Nat) ↦ ec23517_7827_1_408 x x_1

@[reducible] noncomputable def ec23517_7827_1_426.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_410.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_427 :
    (x x_1 : Nat) → ec23517_7827_1_12 x_1 x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x x_1 : Nat) (x_2 : ec23517_7827_1_12 x_1 x) ↦ ec23517_7827_1_406 x x_1 x_2

@[reducible] noncomputable def ec23517_7827_1_428 :
    (x x_1 : Nat) → ec23517_7827_1_12 x_1 x → Fin x :=
  fun (x x_1 : Nat) (x_2 : ec23517_7827_1_12 x_1 x) ↦ ec23517_7827_1_425 x x_1 x_2

@[reducible] noncomputable def ec23517_7827_1_429.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x : Nat) → Fin x → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x : Nat) ↦ ec23517_7827_1_411.{u_1} R inst x

@[reducible] noncomputable def ec23517_7827_1_430 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_422 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_7827_1_431.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (x x_1 : Nat) → ec23517_7827_1_12 x_1 x → @MvPolynomial.{0, u_1} (Fin x) R inst :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (x x_1 : Nat) (x_2 : ec23517_7827_1_12 x_1 x) ↦ ec23517_7827_1_429.{u_1} R inst x (ec23517_7827_1_428 x x_1 x_2)

@[reducible] noncomputable def ec23517_7827_1_432 :
    (x x_1 : Nat) → ec23517_7827_1_12 x_1 x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x x_1 : Nat) (x_2 : ec23517_7827_1_12 x_1 x) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Fin x) (OAI.NumberTheory.Transcendence.Effective.repFin x) (ec23517_7827_1_428 x x_1 x_2)

@[reducible] noncomputable def ec23517_7827_1_433.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec23517_7827_1_426.{u_1} R inst inst_1

@[reducible] noncomputable def ec23517_7827_1_434 :
    (x x_1 : Nat) → ec23517_7827_1_12 x_1 x → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x x_1 : Nat) (x_2 : ec23517_7827_1_12 x_1 x) ↦ ec23517_7827_1_432 x x_1 x_2

@[reducible] noncomputable def ec23517_7827_1_435 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_430 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec23517_7827_1_438 :
    (x x_1 : Nat) → Not (ec23517_7827_1_12 x_1 x) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (x x_1 : Nat) (x_2 : Not (ec23517_7827_1_12 x_1 x)) ↦ ec23517_7827_1_407 x x_1 x_2

@[reducible] noncomputable def ec23517_7827_1_439 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec23517_7827_1_422 token token_1 token_2 token_3

@[reducible] noncomputable def ec23517_7827_1_442.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_134.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_443.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → NonAssocSemiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_132.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_444.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (n : Nat) → Semiring.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_442.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (n : Nat) ↦ @AddMonoidAlgebra.semiring.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_442.{u_1} R inst) (@Finsupp.instAddMonoid.{0, 0} (Fin n) Nat Nat.instAddMonoid)

@[reducible] noncomputable def ec23517_7827_1_445.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (n : Nat) → Mul.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_442.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (n : Nat) ↦ @AddMonoidAlgebra.instMul.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_442.{u_1} R inst) (@Finsupp.instAdd.{0, 0} (Fin n) Nat ec23517_7827_1_9)

@[reducible] noncomputable def ec23517_7827_1_446.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (n : Nat) → NonAssocSemiring.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_442.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (n : Nat) ↦ @AddMonoidAlgebra.nonAssocSemiring.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_442.{u_1} R inst) (@Finsupp.instAddZeroClass.{0, 0} (Fin n) Nat ec23517_7827_1_9)

@[reducible] noncomputable def ec23517_7827_1_447.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (n : Nat) → Zero.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (n : Nat) ↦ @MulZeroClass.toZero.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R inst) (@instMulZeroClassOfSemiring.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R inst) (ec23517_7827_1_444.{u_1} R inst n))

@[reducible] noncomputable def ec23517_7827_1_448.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → NonAssocSemiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_443.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_449.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (n : Nat) → NonAssocSemiring.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_442.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_7827_1_446.{u_1} R inst n

@[reducible] noncomputable def ec23517_7827_1_450.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (n : Nat) → Mul.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_442.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_7827_1_445.{u_1} R inst n

@[reducible] noncomputable def ec23517_7827_1_452.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → NonAssocSemiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_112.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_453.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_108.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_454.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (n : Nat) → Mul.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_453.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (n : Nat) ↦ @AddMonoidAlgebra.instMul.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_453.{u_1} R inst) (@Finsupp.instAdd.{0, 0} (Fin n) Nat ec23517_7827_1_9)

@[reducible] noncomputable def ec23517_7827_1_455.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (n : Nat) → NonAssocSemiring.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_453.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (n : Nat) ↦ @AddMonoidAlgebra.nonAssocSemiring.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_453.{u_1} R inst) (@Finsupp.instAddZeroClass.{0, 0} (Fin n) Nat ec23517_7827_1_9)

@[reducible] noncomputable def ec23517_7827_1_456.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (n : Nat) → Semiring.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_453.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (n : Nat) ↦ @AddMonoidAlgebra.semiring.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_453.{u_1} R inst) (@Finsupp.instAddMonoid.{0, 0} (Fin n) Nat Nat.instAddMonoid)

@[reducible] noncomputable def ec23517_7827_1_457.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (n : Nat) → Zero.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R inst) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (n : Nat) ↦ @MulZeroClass.toZero.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R inst) (@instMulZeroClassOfSemiring.{u_1} (@MvPolynomial.{0, u_1} (Fin n) R inst) (ec23517_7827_1_456.{u_1} R inst n))

@[reducible] noncomputable def ec23517_7827_1_458.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → NonAssocSemiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_452.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_459.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (n : Nat) → NonAssocSemiring.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_453.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_7827_1_455.{u_1} R inst n

@[reducible] noncomputable def ec23517_7827_1_460.{u_1} :
    (R : Type u_1) → (inst : CommSemiring.{u_1} R) → (n : Nat) → Mul.{u_1} (@AddMonoidAlgebra.{u_1, 0} R (@Finsupp.{0, 0} (Fin n) Nat ec23517_7827_1_2) (ec23517_7827_1_453.{u_1} R inst)) :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) (n : Nat) ↦ ec23517_7827_1_454.{u_1} R inst n

@[reducible] noncomputable def ec23517_7827_1_464.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ @CommSemiring.toSemiring.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_465.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Distrib.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ @instDistribOfSemiring.{u_1} R (ec23517_7827_1_464.{u_1} R inst)

@[reducible] noncomputable def ec23517_7827_1_466.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_464.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_467.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Distrib.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_465.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_468.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Semiring.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_466.{u_1} R inst

@[reducible] noncomputable def ec23517_7827_1_469.{u_1} :
    (R : Type u_1) → CommSemiring.{u_1} R → Distrib.{u_1} R :=
  fun (R : Type u_1) (inst : CommSemiring.{u_1} R) ↦ ec23517_7827_1_467.{u_1} R inst

section
variable {α : Type} {R : Type*} [CommSemiring R]
variable (dec : α → R) (n : ℕ)

@[simp] theorem decodePoly_nil : decodePoly dec n [] = 0 := by simp [decodePoly]


@[simp] theorem decodePoly_const (z : α) :
    decodePoly dec n [([], z)] = C (dec z) := by
  simp [decodePoly]

@[simp] theorem decodePoly_append (l r : PolyCode α) :
    decodePoly dec n (l ++ r) = decodePoly dec n l + decodePoly dec n r := by
  simp [decodePoly]

end


end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_PolynomialEncoding
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coverage and correctness of polynomial codes

Every number field admits a coded presentation using a primitive element.
For any such presentation, taking a root of the defining polynomial is
precisely choosing a structural map; the multivariate codes cover all
polynomials; and computing on codes agrees with the usual evaluation.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

variable {K F : Type} [Field K] [Field F]

namespace Coeff

open IntermediateField Polynomial

theorem eval_eq [CharZero F] (q : Coeff) (β : F) :
    q.eval β = Polynomial.aeval β q.val := by
  induction q with
  | nil => rw [eval_nil, val_nil, map_zero]
  | cons r q ih =>
    rw [eval_cons, val_cons, map_add, aeval_C, map_mul, aeval_X, ih]
    simp only [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat, map_div₀,
      map_intCast, map_natCast]

end Coeff

namespace Poly

open MvPolynomial

theorem eval_ofFn' {n : ℕ} (p : Poly) (α : K) (f : K →+* F) (x : Fin n → F) :
    p.eval (f α) (List.ofFn x) = MvPolynomial.eval₂ f x (p.val α n) := by
  change _ = eval₂Hom _ _ _
  rw [Poly.eval, Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly, map_list_sum, List.map_map]
  apply congrArg List.sum
  refine List.map_congr_left fun z _ => ?_
  rw [Function.comp_apply, map_mul, eval₂Hom_C, Coeff.map_eval,
    map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  rw [List.getElem?_ofFn, Function.comp_apply]
  split <;> simp

end Poly

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HomogeneousContactTest
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instIsStrictOrderedRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness of the homogeneous contact test

At a nonexcluded place the test uses primitive coordinates. For an
equation with nonzero value there, it also requires a unit value at
some integral coordinates. This forces the primitive scaling factor
to be integral, so the scaled equation still vanishes after reduction.

When the base field maps to the valuation ring, the guards pass
automatically. Specialization into the divisor gives vanishing after
reduction, and a point over the base field where a nonzero polynomial
does not vanish supplies the unit witness.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

namespace HomogContact

open ContactCode OAI.NumberTheory.Transcendence.Arith

variable {F : Type} [Field F] {n : ℕ} {α : K} {b : Poly}

/-- Standard direction, one equation. -/
theorem check_std [NumberField F] {r : K →+* F} {w : FinPlace F}
    {u : Fin n → F}
    (h : Check true (r α) (fun t => w.abv t ≤ 1) (List.ofFn u) b)
    {a : F} (ha : PrimitiveScale (w.valuation F) r (b.val α n) a) :
    w.valuation F (a * (b.val α n).eval₂ r u) < 1 := by
  rw [← Poly.eval_ofFn']
  by_cases hzero : b.eval (r α) (List.ofFn u) = 0
  · simp [hzero]
  obtain ⟨ws, hlen, hint, hunit⟩ := h.2 rfl hzero
  rw [List.length_ofFn] at hlen
  obtain ⟨v, rfl⟩ : ∃ v : Fin n → F, List.ofFn v = ws := by
    rw [← hlen]
    exact ⟨_, List.ofFn_get ws⟩
  have hint' := ha.eval_le_one (u := v) fun i =>
    (w.abv_le_one_iff _).mp (hint _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  rw [map_mul, ← Poly.eval_ofFn', unit_fin.mp hunit, mul_one] at hint'
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le hint').trans_lt (maximal_fin.mp h.1)

open IsLocalRing

variable [NumberField K] {D : Set X} {c : HomogContact π D} {p : Patch π} {C : ContactCode}

theorem test_std [NumberField F] (h : c.Presented α p C)
    (x : X.pt F) (hx : x.support ∈ p.U) (w : FinPlace F)
    (ht : C.Test ((π.pt x).toRingHom α) (p.coord x) (fun t => w.abv t ≤ 1)) :
    c.hit x w := by
  obtain ⟨ho, flag, r, B, charts, hr, hB⟩ := h
  obtain ⟨pass, piece, mem, ys, hys, zs, hadj, hint, checks⟩ := ht
  rw [charts, List.mem_singleton] at mem
  subst piece
  rw [flag] at hadj checks
  obtain ⟨v, hv, rfl⟩ := (hr x hx).2 ys hys
  obtain ⟨t, ht, rfl, hone⟩ := hadj
  let t' := Units.mk0 t ht
  let u := t' • v
  have heq : (List.ofFn v).map (t * ·) = List.ofFn u := List.map_ofFn
  rw [heq] at hone hint checks
  refine ⟨pass.std ho, u, hv.unit_smul t', ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hone
    exact ⟨fun j => (w.abv_le_one_iff _).mp (hint _ (List.mem_ofFn.mpr ⟨j, rfl⟩)),
      i, by rw [hi, map_one]⟩
  · intro q hq hn
    obtain ⟨a, ha⟩ := exists_primitiveScale (w.valuation F) (π.pt x).toRingHom hn
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hB.symm ▸ hq)
    exact ⟨_, ha, check_std (checks b hb) ha⟩

end HomogContact

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Algorithm_GenericContradiction
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Excluding violations at the generic point

The height and contact tests give the local costs for the inequality
at the generic point. The resulting contradiction verifies the
termination criterion for the search for an exceptional equation.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

open ManySortedModel

set_option synthInstance.maxSize 12288

attribute [local instance] Problem.integral Problem.proper Problem.smooth Problem.proper_f

theorem ec92219_1969_1_61 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) {p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M → Prop} {motive : @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) p → Prop} (t : @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) p), (∀ (w : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (h : p w), motive (@Exists.intro.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M) p w h)) → motive t :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Exists.casesOn.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M)

theorem ec92219_1969_1_67 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) {a b : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec92219_1969_1_9}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec92219_1969_1_9) a b → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec92219_1969_1_9) b a :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @Eq.symm.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec92219_1969_1_9)

theorem ec92219_1969_1_81 :
    ∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) {a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec92219_1969_1_9} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec92219_1969_1_9 → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec92219_1969_1_9) (ec92219_1969_1_23 M) a₂ → @Eq.{1} Prop (f (ec92219_1969_1_23 M)) (f a₂) :=
  fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{1} OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec92219_1969_1_9) Prop (ec92219_1969_1_23 M)

end OAI.NumberTheory.EffectiveVojta.Algorithm
end
end
end


