-- Prove2me | Definitions.hex_56.hex_7e.Def_OAIQ843VT035
-- name    : OAIQ843VT035
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T00:18:20.834485+00:00
-- url     : https://prove2.me/theorems/567e2e2d-8684-5bb9-9bb9-9e8b586038a5
-- title:
--   Definitions bundle OAIQ843VT035 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.truncated_height_inequality`, `OAI.NumberTheory.Vojta.height_bound_on_open` and `OAI.NumberTheory.Vojta.strong_bombieri_lang`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 355 declarations of OpenAI's Lean: 135 definitions, 10 inductive types or structures, 7 instances and 203 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.ModSh.Map.HLinear`, `OAI.NumberTheory.Transcendence.ModSh.Pairing.toSecPairing`, `OAI.NumberTheory.Transcendence.ModSh.ShortExact.conn`, `OAI.NumberTheory.Transcendence.ModSh.ShortExact.connLinear`, `OAI.NumberTheory.Transcendence.ModSh.ShortExact.connOn`, `OAI.NumberTheory.Transcendence.ModSh.exteriorUniversal`, `OAI.NumberTheory.Transcendence.ModSh.hZeroLinear`, `OAI.NumberTheory.Transcendence.ModSh.piH`, `OAI.NumberTheory.Transcendence.ModSh.piHLinear`, `OAI.NumberTheory.Transcendence.ModSh.piHOn`, `OAI.NumberTheory.Transcendence.ModSh.piHOnLinear`, `OAI.NumberTheory.Transcendence.ModSh.tensorUniversal`, `OAI.NumberTheory.Transcendence.QC.Cech.Along`, `OAI.NumberTheory.Transcendence.QC.Cech.Along.backNat`, `OAI.NumberTheory.Transcendence.QC.Cech.Along.endo`, `OAI.NumberTheory.Transcendence.QC.Cech.Full`, `OAI.NumberTheory.Transcendence.QC.Cech.Good`, `OAI.NumberTheory.Transcendence.QC.Cech.Good.equiv`, `OAI.NumberTheory.Transcendence.QC.Cech.Good.residue`, `OAI.NumberTheory.Transcendence.QC.Cech.Good.residueLinear`, `OAI.NumberTheory.Transcendence.QC.Cech.Over`, `OAI.NumberTheory.Transcendence.QC.Cech.aug`, `OAI.NumberTheory.Transcendence.QC.Cech.cech`, `OAI.NumberTheory.Transcendence.QC.Cech.compare`, `OAI.NumberTheory.Transcendence.QC.Cech.compareNat`, `OAI.NumberTheory.Transcendence.QC.Cech.coord`, `OAI.NumberTheory.Transcendence.QC.Cech.derivedAug`, `OAI.NumberTheory.Transcendence.QC.Cech.derivedDiagram`, `OAI.NumberTheory.Transcendence.QC.Cech.derivedMap`, `OAI.NumberTheory.Transcendence.QC.Cech.diagGrow`, `OAI.NumberTheory.Transcendence.QC.Cech.diagMap`, `OAI.NumberTheory.Transcendence.QC.Cech.dim`, `OAI.NumberTheory.Transcendence.QC.Cech.fromGlobal`, `OAI.NumberTheory.Transcendence.QC.Cech.grow`, `OAI.NumberTheory.Transcendence.QC.Cech.map`, `OAI.NumberTheory.Transcendence.QC.Cech.restrict`, `OAI.NumberTheory.Transcendence.QC.Cech.restrictGrow`, `OAI.NumberTheory.Transcendence.QC.Cech.restrictGrowAux`, `OAI.NumberTheory.Transcendence.QC.Cech.secMap`, `OAI.NumberTheory.Transcendence.QC.Cech.topCoord` and 105 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Geo_Cx_QisoLE`, `Transcendence_Geo_QC_Affine`, `Transcendence_Geo_QC_AffineExact`, `Transcendence_Geo_QC_Cech`, `Transcendence_Geo_QC_Cohom`, `Transcendence_Geo_QC_Comparison`, `Transcendence_Geo_QC_DirectImage`, `Transcendence_Geo_QC_LaurentCover`, `Transcendence_Geo_QC_PSpace`, `Transcendence_Geo_QC_PSpaceProof`, `Transcendence_Geo_QC_Plane`, `Transcendence_Geo_QC_Projective`, `Transcendence_Geo_Topos_GodAug`, `Transcendence_Geo_Topos_GodExcision`, `Transcendence_Geo_Topos_Slice`, `Transcendence_ModSh_Comparison`, `Transcendence_ModSh_TensorOperations`, `Transcendence_QC_Comparison`, `Transcendence_RingSh_DirectImage`, `Transcendence_RingSh_SchemeModules`, `Transcendence_ToposInterop_ChartMaps`, `Vojta_Comparison_Archimedean`, `Vojta_Comparison_LineBundle`, `Vojta_Comparison_LocalOrder`, `Vojta_Comparison_Numerical`, `Vojta_Geometry_Comparison_TensorProduct`, `Vojta_Geometry_Lang_CurveDegree`, `Vojta_Geometry_Lang_Specialization`, `Vojta_Geometry_LineBundle_InvertibleSheaves`, `Vojta_Geometry_Logarithmic_BundleProperties`, `Vojta_Geometry_Numerical_ChernClasses`, `Vojta_Geometry_Numerical_CurveDegree`, `Vojta_Geometry_Numerical_CurveResidues`, `Vojta_Geometry_Numerical_HyperplaneSections`, `Vojta_Geometry_Numerical_MorseEstimate`, `Vojta_Geometry_Numerical_RationalEffectivity`, `Vojta_Geometry_Numerical_RestrictionInequalities`, `Vojta_Geometry_Numerical_StalkwiseGluing`, `Vojta_Geometry_Numerical_ZeroDivisorDegree`.
--
--   **Imports.** It imports the published bundle `Def_VojtaTruncated`; the bundles `OAIQ843VT032`, `OAIQ843VT033` and `OAIQ843VT034` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ843VT036`; the proofs of `OAI_NumberTheory_Vojta_Geometry_Lang_integralFiniteness_of_numberFields`, `OAI.NumberTheory.Vojta.Geometry.Lang.integralFiniteness_of_numberFields_s843` and `OAI.NumberTheory.Vojta.truncated_height_inequality`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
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
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Rat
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
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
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
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Connected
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
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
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
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Base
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
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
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
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Trace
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
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.WithBotTop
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
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Operations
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
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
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
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Constructible
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_61.hex_1f.Def_VojtaTruncated
import Definitions.hex_03.hex_44.Def_OAIQ843VT032
import Definitions.hex_dc.hex_c1.Def_OAIQ843VT033
import Definitions.hex_a6.hex_d8.Def_OAIQ843VT034

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Cx_QisoLE
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Cx.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.instIsLinearConstant _root_.OAI.NumberTheory.Transcendence.Cx.Semi.instIsLinearOfFunctor _root_.OAI.NumberTheory.Transcendence.Cx.Semi.instIsLinearTowerOfIsLinear _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quasi-isomorphisms through a degree

`f.QisoLE b` means isomorphism on cohomology up to and including b.

Tower comparison lemmas with diagonal hypotheses (using completed
product totalization, no boundedness condition).
-/

section

namespace OAI.NumberTheory.Transcendence.Cx

namespace Tower.Hom

open CategoryTheory

variable {X : ℕ → Cx} {Y : ℕ → Cx}
variable {T : Tower X} {U : Tower Y}
variable (f : T.Hom U)

set_option maxRecDepth 4000000 in
lemma surjective_tot_H (i)
    (hs : ∀ p, Function.Surjective ((f.app p).H (vdeg i p)))
    (hi : ∀ p, Function.Injective ((f.app (p+1)).H (vdeg (i+1) (p+1)))) :
    Function.Surjective (f.tot.H i) := by
  intro y
  have hh := hs 0
  rw [show vdeg i 0 = i by exact (@_root_.id (@Eq Int (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) i) (@Decidable.byContradiction (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i) (Int.instDecidableEq (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i) fun (a : Not (@Eq Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i)) ↦ @Or.elim (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i) (@LT.lt Int Int.instLTInt i (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) False (@Int.lt_or_gt_of_ne (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i a) (fun (h₁ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@_root_.id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) Int.instLEInt (@Int.sub_nonneg_of_le i (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i
    (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) i h₁)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.nil Int))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.nil Int)))
    (@_root_.id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))))))))) fun (h₂ : @LT.lt Int Int.instLTInt i (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@_root_.id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i
    (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt i (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) h₂)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))
    (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.nil Int))) (@_root_.id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.nil Int))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.nil Int)))))))))))] at hh
  exact f.lift_tot_H y (hh _) fun p =>
    (Cx.fiber.H_zero_iff (by 
                               exact (@_root_.id (@Eq Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg i (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Cx.Tower.vdeg (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@Decidable.byContradiction (@Eq Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (Int.instDecidableEq (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) fun (a : Not (@Eq Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))) ↦ @Or.elim (@LT.lt Int Int.instLTInt (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) False (@Int.lt_or_gt_of_ne (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) a) (fun (h₁ : @LT.lt Int Int.instLTInt (@HAdd.hAdd Int Int Int
    (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@_root_.id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))
    (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@le_of_le_of_eq Int (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat
    (nat_lit 1) (instOfNatNat (nat_lit 1)))))) h₁)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr
    (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.trans Int (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Int.natCast_add p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat
    (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_1 i (@Nat.cast Int instNatCastInt p) (@List.nil Int))) (@_root_.id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
    (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.trans Int (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Int.natCast_add p (@OfNat.ofNat Nat
    (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_1 i (@Nat.cast Int instNatCastInt p) (@List.nil Int))) (@_root_.id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p)
    (@List.nil Int))))))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int
    (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))) fun (h₂ : @LT.lt Int Int.instLTInt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) ↦ @Lean.Omega.Constraint.not_sat'_of_isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))))) (@of_decide_eq_true (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (@_root_.id (@Eq Bool (@Decidable.decide (@Eq Bool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true) (instDecidableEqBool (Lean.Omega.Constraint.isImpossible (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.some Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0)))))) Bool.true)) Bool.true) (@Eq.refl Bool Bool.true))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Lean.Omega.tidy_sat (Lean.Omega.Constraint.mk (@Option.some Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Option.none Int)) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Lean.Omega.Constraint.addInequality_sat (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))
    (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@le_of_le_of_eq Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) Int.instLEInt (@Int.sub_nonneg_of_le (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Int.add_one_le_of_lt (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat
    (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) h₂)) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub)
    (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub)
    (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int
    (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) i (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))
    (@Lean.Omega.Int.sub_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@Eq.trans Int (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Int.natCast_add p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_1 i (@Nat.cast Int instNatCastInt p) (@List.nil Int))) (@_root_.id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList
    (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))
    (@Lean.Omega.Int.add_congr (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1)))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.sub_congr (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo
    (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) i (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.add_congr i (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) i (@Lean.Omega.LinearCombo.coordinate_eval_0 i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat
    (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@Eq.trans Int (@Nat.cast Int instNatCastInt (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Int.natCast_add p (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@Eq.trans Int (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (@Nat.cast Int instNatCastInt p) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat
    (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Lean.Omega.Int.add_congr (@Nat.cast Int instNatCastInt p) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1)
    (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@Nat.cast Int instNatCastInt p) (@Lean.Omega.LinearCombo.coordinate_eval_1 i (@Nat.cast Int instNatCastInt p) (@List.nil Int))) (@_root_.id (@Eq Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@Nat.cast Int instNatCastInt (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))
    (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))) (@_root_.id (@Eq Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (@Eq.refl Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HAdd.hAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HAdd.hAdd Int Int Int (@instHAdd Int Int.instAdd) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int
    (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.add_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.nil Int)) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))))) (@Eq.symm Int (Lean.Omega.LinearCombo.eval (@HSub.hSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt
    (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int))))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (@HSub.hSub Int Int Int (@instHSub Int Int.instSub) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))) (Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int)))))) (Lean.Omega.LinearCombo.sub_eval (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 0) (@instOfNat (nat_lit 0))) (@List.cons Int (@OfNat.ofNat Int
    (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.LinearCombo.mk (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1))) (@List.cons Int (@Neg.neg Int Int.instNegInt (@OfNat.ofNat Int (nat_lit 1) (@instOfNat (nat_lit 1)))) (@List.nil Int)))) (Lean.Omega.Coeffs.ofList (@List.cons Int i (@List.cons Int (@Nat.cast Int instNatCastInt p) (@List.nil Int))))))))))))) _).mpr ⟨hs _, hi p⟩

end Tower.Hom
end OAI.NumberTheory.Transcendence.Cx
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_AffineExact
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Godement exactness for quasi-coherent modules on affines

Here we prove the exactness on single abelian Godement columns. For
each cocycle, choosing local primitives and inducting by binary covers
shows that it admits a primitive. The base case uses the affine-model
calculation of decomposition on binary basic covers.

This file works with an explicit `AffineModel`; see also the
`AcyclicOn` results for scheme affine opens.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC

open CategoryTheory

variable {X : Type} [TopologicalSpace X]

namespace Primitive

/-! ### Local primitives by the sky contraction -/

open Cx.Semi

section

variable {S : Site} {A : AbSh S} {U : Sh S}

lemma extract_cycle {n : ℕ} {s : A.Cell U (n+1)} (hs : A.δ U (n+1) s = 0)
    (p : S.pt) (x : U p) :
    ∃ t, alt (fun a : Fin (n+2) => (A.coface a).app p t) = s p x := by
  have h := δ_eval s p x
  rw [hs, alt_succ, AbSh.coface_zero] at h
  let ex (m : ℕ) : (A.step (m+1)).stalk p →+ (A.step m).stalk p :=
    show Site.G (fun q => (A.step m).stalk q) p →+ (A.step m).stalk p from Site.G.extractAddHom
  have h' := congrArg (ex (n+1)) (sub_eq_zero.mp h.symm)
  rw [map_alt] at h'
  refine ⟨ex n (s p x), Eq.symm ?_⟩
  refine ((A.step (n+1)).sheets.extract_coact p _).symm.trans (h'.trans ?_)
  refine alt_congr fun a => ?_
  rw [AbSh.coface_succ]
  exact Site.G.extract_map (fun q => (A.coface a).app q) _

end

/-! ### Columns on opens, gluing of primitives -/

variable (F : AbSh (TopSite X))

variable {F} {U V W : Opens X} {n : ℕ}

lemma d_res (h : V ≤ U) (t : Col F U n) : d F V n (res h t) = res h (d F U n t) :=
  F.δ_res _ n t

lemma surjective_res (h : V ≤ U) : Surjective (res (F := F) (n := n) h) :=
  F.flatCx.res_step_surj n ((TopSite X).yonMap (homOfLE h))
    (by rintro _ ⟨⟩ ⟨⟩ _; rfl) 0


variable {s : Col F U (n+1)}

lemma Has.mono (hs : Has s V) (h : W ≤ V) : Has s W := by
  obtain ⟨le,t,e⟩ := hs
  exact ⟨h.trans le, res h t, (d_res _ _).trans <| congrArg (res h) e⟩

lemma has_local (hs : d F U (n+1) s = 0) (x : X) (hx : x ∈ U) :
    ∃ V, x ∈ V ∧ Has s V := by
  obtain ⟨t,ht⟩ := extract_cycle hs x ⟨hx⟩
  obtain ⟨V,hv,i,-,v,rfl⟩ := (F.step n).sheets.exists_sec_over (U := U) ⟨hx⟩ t
  obtain ⟨W,hw,j,-,e⟩ := Sheets.local_res_eq hv (d F V n v)
    (res (leOfHom i) s) ((δ_eval (show Col F V n from v) x hv).trans ht)
  exact ⟨W, hw.down, (leOfHom j).trans (leOfHom i), res (leOfHom j) v,
    (d_res _ _).trans e⟩

lemma Has.sup (hv : Has s V) (hw : Has s W) (split : Splits F n V W) : Has s (V ⊔ W) := by
  obtain ⟨i,v,hv⟩ := hv
  obtain ⟨j,w,hw⟩ := hw
  obtain ⟨v',w',dv,dw,e⟩ := split (res inf_le_left v - res inf_le_right w) (by
    rw [map_sub, d_res, d_res, hv, hw, sub_eq_zero]; rfl)
  have hi : res (V := V ⊓ W) inf_le_left (v-v') = res inf_le_right (w+w') := by
    rw [map_sub, map_add]
    exact sub_eq_iff_eq_add.mpr <| by rw [sub_eq_iff_eq_add.mp e]; abel
  obtain ⟨t,tv,tw⟩ := Sheets.glue_two (v-v') (w+w')
    (fun x a b => congrArg (fun s => s x ⟨a,b⟩) hi)
  refine ⟨sup_le i j,t,AbSh.sectionsOn_ext ?_⟩
  have h₁ : res (V := V) le_sup_left (d F _ n t) = res i s := by
    erw [← d_res, show res _ t = _ from tv, map_sub, hv, dv, sub_zero]
  have h₂ : res (V := W) le_sup_right (d F _ n t) = res j s := by
    erw [← d_res, show res _ t = _ from tw, map_add, hw, dw, add_zero]
  rintro x ⟨hx|hx⟩
  · exact congrArg (fun s => s x ⟨hx⟩) h₁
  · exact congrArg (fun s => s x ⟨hx⟩) h₂

lemma splits_succ (he : Exact (d F (V ⊓ W) n) (d F (V ⊓ W) (n+1))) :
    Splits F (n+1) V W := by
  intro t ht
  obtain ⟨t, rfl⟩ := (he t).mp ht
  obtain ⟨v, rfl⟩ := surjective_res inf_le_left t
  exact ⟨d F V n v, 0, dd v, map_zero _, by rw [map_zero, add_zero, d_res]⟩

/-! ### Basic opens of a spectrum -/

variable {A : Type*} [CommRing A]
variable {p : X ≃ₜ PrimeSpectrum A}

lemma exact_of_split
    (split : ∀ a b c, basic p a = basic p b ⊔ basic p c →
      Splits F n (basic p b) (basic p c))
    (a : A) :
    Exact (d F (basic p a) n) (d F (basic p a) (n+1)) := by
  intro t
  constructor
  · intro ht
    obtain ⟨_,s,hs⟩ := basic_binary p (Has t) (a := a) has_empty
      (fun _ _ le h => h.mono le)
      (fun a b c e hb hc => by rw [e]; exact hb.sup hc (split _ _ _ e))
      (fun x hx => by
        obtain ⟨V,hv,ht⟩ := has_local ht x hx
        obtain ⟨b,hb,i⟩ := exists_basic p (V.isOpen.mem_nhds hv)
        exact ⟨b,hb,ht.mono i⟩)
    exact ⟨s,hs⟩
  · rintro ⟨s,rfl⟩
    exact dd _

variable {D : Type*} [AddCommGroup D] [Module A D]
variable [∀ x, Module A (F.stalk x)] {i : ∀ x, D →ₗ[A] F.stalk x}

lemma exact_affine (h : AffineModel p F.sheets i) (n : ℕ) (a : A) :
    Exact (d F (basic p a) n) (d F (basic p a) (n+1)) := by
  induction n generalizing a with
  | zero => exact exact_of_split (split_zero h) a
  | succ n ih =>
    exact exact_of_split (fun _ _ _ _ => splits_succ (by rw [← basic_mul]; exact ih _)) a

end Primitive
end QC
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Cohom
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_scalar _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.powMap_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.powMul_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sectionOfReg_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_global _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_global _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cohomology for sheaves of modules

Wrappers around the `AbSh` cohomology API; `M.H i` is `M.ab.H i`.
Use `letI := M.scalar α`, where `α : A →+* R.Sections`, to get a module
structure over `A` (also on `M.HOn U i`).

Maps on cohomology are additive homs by default; see also `HLinear`,
`HOnLinear`. For long exact sequences see `ShortExact`.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace ModSh

variable {S T Z : Site}
variable {R : RingSh S} {P : RingSh T} {Q : RingSh Z}
variable {f : Geom T S} {g : Geom Z T}
variable {φ : RingSh.Map f R P} {ψ : RingSh.Map g P Q}
variable {A B : Type*} [CommRing A] [CommRing B] {σ : A →+* B}
variable {U : Sh S} {U' : Sh S} {U'' : Sh S}
variable {V : Sh T} {V' : Sh T} {W : Sh Z}

section
variable (M : ModSh R)

variable (α : A →+* R.Sections)

lemma hZero_smul (a : A) (s) :
    letI := M.scalar α
    M.hZero (α a • s) = a • M.hZero s :=
  letI := M.scalar α
  M.ab.hZero_smul a s

def hZeroLinear :
    letI := Module.compHom M.Sections α
    letI := M.scalar α
    M.Sections ≃ₗ[A] M.H 0 :=
  letI := Module.compHom M.Sections α
  letI := M.scalar α
  { M.hZero with map_smul' := M.hZero_smul α }

end

variable {M : ModSh R} {M' : ModSh R} {M'' : ModSh R}
variable {N : ModSh P} {N' : ModSh P} {L : ModSh Q}

namespace Map

variable (u : Map φ M N)
variable {α : A →+* R.Sections} {β : B →+* P.Sections}
variable (h : φ.LiesOver σ α β)
include h

lemma H_smul (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    letI := N.scalar β
    u.H i (a • x) = σ a • u.H i x :=
  letI := M.scalar α
  letI := N.scalar β
  (u.semilinear_arrow h).H_smul i a x

def HLinear (i : ℤ) :
    letI := M.scalar α
    letI := N.scalar β
    M.H i →ₛₗ[σ] N.H i :=
  letI := M.scalar α
  letI := N.scalar β
  ⟨u.H i, u.H_smul h i⟩

end Map

/-! ### Finite direct sums -/

section
variable {ι : Type*} (D : ι → ModSh R)

section
variable [Fintype ι] [DecidableEq ι]

lemma piHOn_left (U : Sh S) (i : ℤ) (x : (pi D).HOn U i) :
    ∑ j, (single D j).HOn U i ((proj D j).HOn U i x) = x := by
  have e := congrArg (fun u => u.HOn U i x) (sum_single_comp_proj D)
  simpa only [Hom.sum_HOn, Hom.comp_HOn, Hom.id_HOn, AddMonoidHom.finsetSum_apply] using! e

lemma piHOn_right (U : Sh S) (i : ℤ) (x : ∀ j, (D j).HOn U i) (j : ι) :
    (proj D j).HOn U i (∑ k, (single D k).HOn U i (x k)) = x j := by
  rw [map_sum]
  simp only [← AddMonoidHom.comp_apply, ← Hom.comp_HOn]
  rw [Finset.sum_eq_single j]
  · have : (proj D j).comp (single D j) = .id _ := by ext; simp
    simp [this]
  · intro k _ h
    have : (proj D j).comp (single D k) = 0 := by ext; simp [h.symm]
    simp [this]
  · simp
end

variable [Finite ι]

def piHOn (U : Sh S) (i : ℤ) : (pi D).HOn U i ≃+ (∀ j, (D j).HOn U i) := by
  classical
  letI := Fintype.ofFinite ι
  exact {
    toFun x j := (proj D j).HOn U i x
    map_add' x y := funext (fun j => map_add ((proj D j).HOn U i) x y)
    invFun x := ∑ j, (single D j).HOn U i (x j)
    left_inv x := by dsimp only; convert piHOn_left D U i x
    right_inv x := by dsimp only; funext j; convert piHOn_right D U i x j }

def piH (i : ℤ) : (pi D).H i ≃+ (∀ j, (D j).H i) :=
  piHOn D (Sh.const S Unit) i

variable (α : A →+* R.Sections)

def piHOnLinear (U : Sh S) (i : ℤ) :
    letI := (pi D).scalar α
    letI := fun j => (D j).scalar α
    (pi D).HOn U i ≃ₗ[A] (∀ j, (D j).HOn U i) :=
  letI := (pi D).scalar α
  letI := fun j => (D j).scalar α
  { piHOn D U i with
    map_smul' a x := funext fun j => (proj D j).HOn_smul α U i a x }

def piHLinear (i : ℤ) :
    letI := (pi D).scalar α
    letI := fun j => (D j).scalar α
    (pi D).H i ≃ₗ[A] (∀ j, (D j).H i) :=
  piHOnLinear D α _ i

end

/-! ### Isomorphisms -/

/-! ### Exact sequences -/

namespace ShortExact

variable {u : M.Hom M'} {v : M'.Hom M''}
variable (s : ShortExact u v)
include s

lemma ab : AbSh.ShortExact u.ab v.ab := ⟨s.inj, s.exact, s.surj⟩

/-- Boundary map (take differential of a lift in Godement cochains). -/
def connOn (U : Sh S) ⦃i j : ℤ⦄ (h : i + 1 = j) : M''.HOn U i →+ M.HOn U j :=
  s.ab.connOn U h

def conn ⦃i j : ℤ⦄ (h : i + 1 = j) : M''.H i →+ M.H j :=
  s.ab.conn h

lemma les : Cx.LES u.H v.H s.conn := s.ab.les

variable {i j : ℤ}

section
variable (α : A →+* R.Sections)

lemma connOn_smul (U : Sh S) (h : i + 1 = j) (a : A) (x) :
    letI := M.scalar α
    letI := M''.scalar α
    s.connOn U h (a • x) = a • s.connOn U h x :=
  letI := M.scalar α
  letI := M'.scalar α
  letI := M''.scalar α
  s.ab.connOn_smul (u.linear_ab α) (v.linear_ab α) U h a x

lemma conn_smul (h : i + 1 = j) (a : A) (x) :
    letI := M.scalar α
    letI := M''.scalar α
    s.conn h (a • x) = a • s.conn h x :=
  s.connOn_smul α (Sh.const S Unit) h a x

def connLinear (h : i + 1 = j) :
    letI := M.scalar α
    letI := M''.scalar α
    M''.H i →ₗ[A] M.H j :=
  letI := M.scalar α
  letI := M''.scalar α
  ⟨s.conn h, s.conn_smul α h⟩

end

lemma surjective_sections (h : M.Acyclic) : Surjective v.sections :=
  s.ab.surjective_onSection_of_acyclicOn h

end ShortExact

end ModSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_GodAug
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Godement augmentation

* The augmentation is a quasi-isomorphism for bounded below complexes.
* On any domain, in the lowest degree it gives isomorphism
  from sections cohomology to hypercohomology (and injective in next degree).
* Also: tower stalk comparison whenever finite diagonal.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site}

namespace CxSh

namespace Tower

open Cx.Tower (vdeg)
open scoped Cx.Tower

variable {X : ℕ → CxSh S} (T : Tower X)

lemma proj_bijective {b} (h : ∀ n, (X n).IsGE b) (p i) :
    Function.Bijective ((T.proj p).f i) :=
  T.proj_bijective_on (Sh.const S Unit) (fun n q _ => h n q) (p := p) () i

end Tower

variable (A : CxSh S)

lemma godProj_bijective (h : A.BoundedBelow) (p i) :
    Function.Bijective ((A.godProj p).f i) := by
  obtain ⟨b,h⟩ := h
  exact A.cosimp.tower.proj_bijective h.step p i

/-- The Godement complex is a resolution (bounded below). -/
lemma augment_qiso (h : A.BoundedBelow) : A.augment.Qiso :=
  fun p => ((A.godProj p).qiso_of_bijective (A.godProj_bijective h p)).cancel_left
    (A.qiso_proj_augment p)

end CxSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_Slice
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Slice invariance

Invariance of discontinuous data for an arrow is enough to get
invariance of cochains for pieces bijective on total points.

Given `Piece.IsSlice`, invariance of stalks implies invariance of
data, ordinary and Godement sections, and resolution. We also get
quasi-isomorphism versions for cochains.
-/

section

open Function

namespace OAI.NumberTheory.Transcendence.CxSh.Arrow

variable {S : Site} {T : Site}
variable {A : CxSh T} {B : CxSh S}
variable {U : Sh T} {V : Sh S}
variable (u : A.Arrow B) {k : Sh.Piece u.base U V}

lemma bijective_onCochains (hk : Bijective k.total) (i : ℤ)
    (h : ∀ p, V p → Bijective (u.dataMap p i)) :
    Bijective ((u.onCochains k).f i) := by
  rw [← Bijective.of_comp_iff' (B.dataEval_bijective V i)]
  have h' := (Sh.Piece.bijective_act (A := fun p => A.godData i p) hk h).comp
    (A.dataEval_bijective U i)
  refine (congrArg Bijective ?_).mp h'
  exact funext fun s => funext fun _ => funext fun x =>
    (u.dataEval_onCochains k x s).symm

section

variable (hk : k.IsSlice) (h : ∀ p, V p → ∀ i, Bijective ((u.app p).f i))
include hk h

lemma bijective_onCochains_of_slice (i) :
    Bijective ((u.onCochains k).f i) :=
  u.bijective_onCochains hk.bijective i fun p x => u.bijective_dataMap hk h p x i

end

section

variable {u} (hu : u.IsPull) (hk : k.IsSlice)
include hu hk

lemma IsPull.onCochains_of_slice (i) : Bijective ((u.onCochains k).f i) :=
  u.bijective_onCochains_of_slice hk (fun p _ => hu p) i

end

end OAI.NumberTheory.Transcendence.CxSh.Arrow
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_DirectImage
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct-image and slice criteria for cohomology

* The `IsPush` condition on arrows of (complexes of) sheaves, via
  `Geom.IsPush` on sheets. Thus `IsPush` says that the arrow identifies
  its source with the (termwise) direct image.
* The induced map on cohomology is bijective if there is a basis over
  whose preimages the target is acyclic, or along a closed embedding.
* Consequently the same holds for sheaves of modules.
* Also slice wrappers. On spaces, the slice criterion of `Geo.Topos.Slice`
  is equivalent to homeomorphism on the étalé spaces via `k.etaleMap`.
  This gives the `TopSite.LocalSlice` assembly step.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

section Top

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Acyclicity over a topological space -/

/-! ### Closed embeddings -/

variable {f : Geom (TopSite Y) (TopSite X)}
variable {B : CxSh (TopSite Y)} {B' : CxSh (TopSite Y)}
variable {A : CxSh (TopSite X)}

lemma Geom.qiso_pushToR_closed (hf : IsClosedEmbedding f) (hb : B.BoundedBelow) :
    (f.pushToR B).Qiso :=
  (B.augment_qiso hb).push_closed hf

lemma AbSh.acyclicFor_closed (M : AbSh (TopSite Y)) (hf : IsClosedEmbedding f) :
    M.AcyclicFor f :=
  Geom.qiso_pushToR_closed hf (single.boundedBelow M 0)

/-! ### Slice invariance on spaces -/

/-! ### Restricting to opens -/

end Top
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Topos_GodExcision
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAdd _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instNeg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulInt _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSMulNat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instSub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.instZero _root_.OAI.NumberTheory.Transcendence.Cell.instFactLinearPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxCohTransOfFunctorOpposite _root_.OAI.NumberTheory.Transcendence.Cell.instIsIsoCxPull _root_.OAI.NumberTheory.Transcendence.Cell.instIsScalarTowerCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instSMulCommClassCarrierECohOfObjOppositeCx _root_.OAI.NumberTheory.Transcendence.Cell.instScalarFOppositeCohFunctor _root_.OAI.NumberTheory.Transcendence.Cell.instSubsingletonCarrierECohEmpty _root_.OAI.NumberTheory.Transcendence.Cell.scalar _root_.OAI.NumberTheory.Transcendence.Coeffs.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.Cx.Hom.module _root_.OAI.NumberTheory.Transcendence.Cx.NatX.module _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.Cx.cone.instScalar _root_.OAI.NumberTheory.Transcendence.Cx.cone.instSubsingletonCarrierEOfHAddIntOfNat _root_.OAI.NumberTheory.Transcendence.Cx.moduleHom _root_.OAI.NumberTheory.Transcendence.Cx.moduleNat _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulConst _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulConst _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.hZeroOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.hZero_smul _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.AbSh.resH_id _root_.OAI.NumberTheory.Transcendence.AbSh.resH_smul _root_.OAI.NumberTheory.Transcendence.AbSh.res_id _root_.OAI.NumberTheory.Transcendence.AbSh.res_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquivOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquiv_smul _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromConst_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromPull_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_mk _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.mk_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.toConst_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.toPull_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.val_mk _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_H _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_app _root_.OAI.NumberTheory.Transcendence.AbSh.δ_aug _root_.OAI.NumberTheory.Transcendence.AbSh.δ_smul _root_.OAI.NumberTheory.Transcendence.AbSh.δ_δ _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_add _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_mat _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_vert _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.Cochain.val_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.Cut.val_pull_incl _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShiftLinear_symm_apply _root_.OAI.NumberTheory.Transcendence.Cell.HShift_cl _root_.OAI.NumberTheory.Transcendence.Cell.HShift_reindex _root_.OAI.NumberTheory.Transcendence.Cell.HShift_smul _root_.OAI.NumberTheory.Transcendence.Cell.HShift_symm_smul _root_.OAI.NumberTheory.Transcendence.Cell.cohEEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.cohNatIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_add _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_id _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_neg _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_ofNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_sub _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zero _root_.OAI.NumberTheory.Transcendence.Cell.cohNat_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.cohPairIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_hom_val _root_.OAI.NumberTheory.Transcendence.Cell.cohShiftIso_inv_val _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_hom_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohSingleIso_inv_apply _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_map _root_.OAI.NumberTheory.Transcendence.Cell.cohTransFunctor_obj _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_comp _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_id _root_.OAI.NumberTheory.Transcendence.Cell.cohTrans_toNatTrans _root_.OAI.NumberTheory.Transcendence.Cell.coneδ_smul _root_.OAI.NumberTheory.Transcendence.Cell.eShift_symm_val _root_.OAI.NumberTheory.Transcendence.Cell.eShift_val _root_.OAI.NumberTheory.Transcendence.Cell.ev_apply _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_fst_act _root_.OAI.NumberTheory.Transcendence.Cell.fiberPs_snd_act _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.fst_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.peelHEquivLinear_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullAdd_apply _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.pullIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.pull_add _root_.OAI.NumberTheory.Transcendence.Cell.pull_comp _root_.OAI.NumberTheory.Transcendence.Cell.pull_id _root_.OAI.NumberTheory.Transcendence.Cell.pull_neg _root_.OAI.NumberTheory.Transcendence.Cell.pull_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.pull_sub _root_.OAI.NumberTheory.Transcendence.Cell.pull_zero _root_.OAI.NumberTheory.Transcendence.Cell.pull_zsmul _root_.OAI.NumberTheory.Transcendence.Cell.reindex_HShift _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohFiberIso _root_.OAI.NumberTheory.Transcendence.Cell.snd_cohPairIso _root_.OAI.NumberTheory.Transcendence.Cell.val_add _root_.OAI.NumberTheory.Transcendence.Cell.val_cohAlong _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_cohConeIso_inv_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_cohEEquiv_symm _root_.OAI.NumberTheory.Transcendence.Cell.val_cohFiberIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_cohMapIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_cohNat _root_.OAI.NumberTheory.Transcendence.Cell.val_cohTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_fst_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_neg _root_.OAI.NumberTheory.Transcendence.Cell.val_nsmul _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_inCone _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_hom _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapIdIso_inv _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_mapTrans _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inl _root_.OAI.NumberTheory.Transcendence.Cell.val_pull_πCone_inr _root_.OAI.NumberTheory.Transcendence.Cell.val_reindex _root_.OAI.NumberTheory.Transcendence.Cell.val_smul _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_cohConeIso _root_.OAI.NumberTheory.Transcendence.Cell.val_snd_eCone _root_.OAI.NumberTheory.Transcendence.Cell.val_sub _root_.OAI.NumberTheory.Transcendence.Cell.val_sum _root_.OAI.NumberTheory.Transcendence.Cell.val_toFiberCell _root_.OAI.NumberTheory.Transcendence.Cell.val_zero _root_.OAI.NumberTheory.Transcendence.Cell.val_zsmul _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.comp_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_base _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.Arrow.id_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.arrow_app _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_arrow _root_.OAI.NumberTheory.Transcendence.Coeffs.Hom.const_id _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Coeffs.map_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_left _root_.OAI.NumberTheory.Transcendence.Cx.Hom.binv_f_right _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.Hom.sum_f _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.add_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.ofEq_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.post_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.pre_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.smul_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.sum_app_s _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.symm_app _root_.OAI.NumberTheory.Transcendence.Cx.HomotopyF.trans_app _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_comp _root_.OAI.NumberTheory.Transcendence.Cx.NatX.cell_id _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_map _root_.OAI.NumberTheory.Transcendence.Cx.NatX.fiberPs_obj _root_.OAI.NumberTheory.Transcendence.Cx.NatX.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.desc_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.fst_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.homotopy_s _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_hom_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.iso_inv_f _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_iso_hom _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ofEq _root_.OAI.NumberTheory.Transcendence.Cx.cone.mapHomotopy_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_id _root_.OAI.NumberTheory.Transcendence.Cx.cone.map_ι _root_.OAI.NumberTheory.Transcendence.Cx.cone.mk_eta _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_d _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_mk _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_reindex _root_.OAI.NumberTheory.Transcendence.Cx.cone.snd_smul _root_.OAI.NumberTheory.Transcendence.Cx.cone.ι_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_map _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_mapHomotopy _root_.OAI.NumberTheory.Transcendence.Cx.cone.π_ι _root_.OAI.NumberTheory.Transcendence.Cx.coneF.desc_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_hom_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.iso_inv_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF.ι_desc _root_.OAI.NumberTheory.Transcendence.Cx.coneF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.coneF_map _root_.OAI.NumberTheory.Transcendence.Cx.coneF_obj _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.lift_π _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.ι_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF.π_app _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_map _root_.OAI.NumberTheory.Transcendence.Cx.fiberF_obj _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_apply _root_.OAI.NumberTheory.Transcendence.Cx.isoHEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_hom_inv_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.iso_inv_hom_H_apply _root_.OAI.NumberTheory.Transcendence.Cx.shiftF.map_app _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_map _root_.OAI.NumberTheory.Transcendence.Cx.shiftF_obj _root_.OAI.NumberTheory.Transcendence.Cx.smul_H _root_.OAI.NumberTheory.Transcendence.Cx.smul_app _root_.OAI.NumberTheory.Transcendence.Cx.smul_f _root_.OAI.NumberTheory.Transcendence.Cx.sum_H _root_.OAI.NumberTheory.Transcendence.Cx.sum_f _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_inclCol _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_reindex _root_.OAI.NumberTheory.Transcendence.CxSh.resOpen_refl _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.powMul_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sectionOfReg_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_germ _root_.OAI.NumberTheory.Transcendence.Site.G.bundle_split _root_.OAI.NumberTheory.Transcendence.Site.G.extract_bundle _root_.OAI.NumberTheory.Transcendence.Site.G.split_bundle _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Sites.Map.comp_app _root_.OAI.NumberTheory.Transcendence.Sites.Map.id_app _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp _root_.OAI.NumberTheory.Transcendence.ZArrow.act_comp' _root_.OAI.NumberTheory.Transcendence.ZArrow.act_delta _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of _root_.OAI.NumberTheory.Transcendence.ZArrow.act_of'
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Excision for Godement cochains

A pushout of sections domains, along one mono, gives a short exact
sequence on Godement cochains. We express the pushout condition pointwise.
-/

section

namespace OAI.NumberTheory.Transcendence

namespace CxSh

variable {S : Site} (A : CxSh S)
  {W : Sh S} {Z : Sh S} {Y : Sh S} {X : Sh S}
  (a : W.Hom Z) (b : W.Hom Y) (i : Z.Hom X) (f : Y.Hom X)
  (h : ∀ p, Excises (a p) (b p) (i p) (f p))
  {n : ℤ}

include h

lemma glue_cochains (u : (A.cochains Z).E n) (v : (A.cochains Y).E n)
    (e : (A.god.res a).f n u = (A.god.res b).f n v) :
    ∃ s, (A.god.res i).f n s = u ∧ (A.god.res f).f n s = v := by
  choose t h₁ h₂ using fun p => (h p).glue
    (fun z => A.dataEval Z p z n u) (fun y => A.dataEval Y p y n v)
    (fun w => congrArg (A.dataEval W p w n) e)
  obtain ⟨s,hs⟩ := A.dataEval_exists t
  exact ⟨s,A.dataEval_ext fun p z => (hs p _).trans (h₁ p z),
    A.dataEval_ext fun p y => (hs p _).trans (h₂ p y)⟩

lemma shortExact_excision :
    Cx.ShortExact (Cx.prod.lift (A.god.res i) (A.god.res f))
      (Cx.MV.diff (A.god.res a) (A.god.res b)) where
  inj n _ _ e := by
    refine section_ext fun p x => ?_
    rcases (h p).cover x with ⟨z,rfl⟩ | ⟨y,rfl⟩
    · exact congrArg ((A.god.sectionEval Z p z).f n) (congrArg Cx.prod.fst e)
    · exact congrArg ((A.god.sectionEval Y p y).f n) (congrArg Cx.prod.snd e)
  exact n uv := by
    rw [Cx.MV.diff_f, sub_eq_zero]
    constructor
    · intro e
      obtain ⟨s,hu,hv⟩ := A.glue_cochains a b i f h _ _ e
      exact ⟨s,Cx.prod.ext hu hv⟩
    · rintro ⟨s,rfl⟩
      exact section_ext fun p w => congrArg
        (fun x => (A.god.sectionEval X p x).f n s) ((h p).comm w)
  surj n t := by
    -- Or use res_god_surj (TopSite.Acyclic)
    obtain ⟨v,hv⟩ := A.dataEval_exists (X := Y) (fun p =>
      Function.extend (b p) (fun w => A.dataEval W p w n (-t)) (fun _ => 0))
    have e : (A.god.res b).f n v = -t := A.dataEval_ext fun p w =>
      (hv p (b p w)).trans ((h p).mono'.extend_apply _ _ w)
    exact ⟨Cx.prod.mk 0 v, by simp [e]⟩

end CxSh
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Affine
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Acyclicity and bounds for quasi-coherent modules

* `QC.AffineModel.acyclic` for sheaves of the explicit affine form.
* `ModSh.QC.acyclic`, `acyclicOn` on a scheme.
* `CxSh.intoCochains_qiso_affine` for termwise quasi-coherent complexes.
* Compatibility with direct image along affine morphisms.
* Tools for vanishing on open covers; cohomological dimension bounds
  for quasi-coherent modules on qcqs schemes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open AlgebraicGeometry CategoryTheory

section
variable {X : Type} [TopologicalSpace X]
variable {A : Type*} [CommRing A] {D : Type*} [AddCommGroup D] [Module A D]
variable {p : X ≃ₜ PrimeSpectrum A}
variable {F : AbSh (TopSite X)} [∀ x, Module A (F.stalk x)]
variable {i : ∀ x, D →ₗ[A] F.stalk x}

namespace QC.AffineModel

lemma acyclicOn_basic (h : AffineModel p F.sheets i) (a : A) :
    F.AcyclicOn ((TopSite X).yon (basic p a)) :=
  AbSh.ExactOn.acyclicOn fun n => Primitive.exact_affine h n a

lemma acyclic (h : AffineModel p F.sheets i) :
    F.Acyclic := by
  rw [← F.acyclicOn_top_iff, ← basic_one p]
  exact h.acyclicOn_basic 1

end QC.AffineModel

end

/-! ### Schemes -/

/-! ### Mayer–Vietoris tools on opens of spaces -/

namespace CxSh

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (A : CxSh (TopSite X)) {B : CxSh (TopSite Y)} {C : CxSh (TopSite Z)}
variable {U U' U'' : Opens X} {V V' : Opens Y} {W : Opens Z}
variable {R T : Type*} [Ring R] [Ring T]

lemma shortExact_opens {D P Q I : Opens X}
    (l : P ≤ D) (r : Q ≤ D) (a : I ≤ P) (b : I ≤ Q) (c : D ≤ P ⊔ Q) (d : P ⊓ Q ≤ I) :
    Cx.ShortExact (Cx.prod.lift (A.resOpen l) (A.resOpen r))
      (Cx.MV.diff (A.resOpen a) (A.resOpen b)) := by
  apply A.shortExact_excision
  intro x
  exact {
    comm _ := pt_sub _ _
    mono _ _ _ := pt_sub _ _
    mono' _ _ _ := pt_sub _ _
    pull hp hq _ := ⟨⟨d ⟨hp.down,hq.down⟩⟩, pt_sub _ _, pt_sub _ _⟩
    lifts hx h := by
      rcases c hx.down with hp|hq
      · exact (h ⟨⟨hp⟩, pt_sub _ _⟩).elim
      · exact ⟨⟨hq⟩, pt_sub _ _, fun _ _ => pt_sub _ _⟩ }

lemma shortExact_sup (P Q : Opens X) :
    Cx.ShortExact (Cx.prod.lift (A.resOpen (U := P ⊔ Q) le_sup_left) (A.resOpen le_sup_right))
      (Cx.MV.diff (A.resOpen (U' := P ⊓ Q) inf_le_left) (A.resOpen inf_le_right)) :=
  A.shortExact_opens _ _ _ _ le_rfl le_rfl

lemma cart_sup (P Q : Opens X) :
    Cx.IsCart (A.resOpen (U := P ⊔ Q) le_sup_left) (A.resOpen le_sup_right)
      (A.resOpen (U' := P ⊓ Q) inf_le_left) (A.resOpen inf_le_right) :=
  .of_shortExact (A.shortExact_sup P Q)

end CxSh

/-! ### A uniform dimension bound for qcqs schemes -/

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Cech
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.powMap_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.powMul_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sectionOfReg_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_global _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_global _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite Čech descent

For an ordered finite open cover acyclic on all nonempty-indexed
intersections, identify sheaf cohomology with the cohomology of
an explicit Čech complex, using cube cells and derived
Mayer–Vietoris. The identification `Good.equiv` is functorial
for maps of sheaves and spaces compatible with the covers.
We also develop more concrete tools for calculations:

* The last term is just sections on the total intersection; we
  call the class map to top sheaf cohomology `residue`.
* Given an operation `Along` for mapping localized sections
  (on the intersection with one fixed cover member) back to
  sections, the resulting Čech endomorphism kills higher cohomology.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC.Cech
open CategoryTheory Opposite

universe u v w
variable {ι X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

section
variable [LinearOrder ι] [Fintype ι]
  (P : (Cube ι)ᵒᵖ ⥤ Cx.{u}) {Q : (Cube ι)ᵒᵖ ⥤ Cx.{v}}

/-- Čech augmentation. -/
def aug : P.obj (op Cube.empty) ⟶ₖ (Cube.punctBase ι).coh P :=
  (Cell.pull P (Cube.augBase ι)).comp (Cell.cohSingleIso P _).inv

lemma qiso_aug (h : ((Cube.baseCell ι).coh P).Acyclic) : (aug P).Qiso :=
  ((Cube.qiso_pull_augBase P).mpr h).comp (Cx.iso_qiso (Cell.cohSingleIso P _).symm)


variable {P}
lemma aug_nat (f : Cx.NatX P Q) :
    ((Cube.punctBase ι).cohNat f).comp (aug P) =
      (aug Q).comp (f.app (op Cube.empty)) := by
  unfold aug
  rw [← Cx.Hom.comp_assoc, ← Cell.cohNat_naturality, Cx.Hom.comp_assoc, Cx.Hom.comp_assoc]
  congr 1
  ext n x a q
  by_cases h : q = n
  · subst q
    simp
  · rw [Cell.Cochain.supp, Cell.Cochain.supp] <;> simpa using h

end

variable (U : ι → Opens X) (V : ι → Opens Y)

lemma mem_inter {s : Finset ι} {x : X} :
    x ∈ inter U s ↔ ∀ i ∈ s, x ∈ U i := by
  classical
  simp only [inter, Cube.opens_obj, unop_op, ← Finset.inf_eq_iInf]
  induction s using Finset.induction_on <;> simp [*]

def Over (f : Geom (TopSite Y) (TopSite X)) : Prop :=
  ∀ i, V i ≤ f.invOpen (U i)

lemma Over.inter {U : ι → Opens X} {V : ι → Opens Y}
    {f : Geom (TopSite Y) (TopSite X)} (h : Over U V f) (s : Finset ι) :
    inter V s ≤ f.invOpen (inter U s) :=
  fun _ hx => (mem_inter _).mpr fun i hi => h i ((mem_inter _).mp hx i hi)

section
variable (A : CxSh (TopSite X)) {B : CxSh (TopSite Y)}

abbrev derivedDiagram := (Cube.opens U).op ⋙ derivedOpens A

variable {U V A}
def derivedMap (u : A.Arrow B) (h : Over U V u.base) :
    Cx.NatX (derivedDiagram U A) (derivedDiagram V B) where
  app s := u.onOpen (h.inter s.unop.unop)
  naturality _ := rfl


variable [LinearOrder ι] [Fintype ι] (U A)

def derivedAug : A.Rsections ⟶ₖ (Cube.punctBase ι).coh (derivedDiagram U A) :=
  (aug _).comp (A.topRes (inter U ∅))

lemma qiso_derivedAug (h : (⨆ i, U i) = ⊤) :
    (derivedAug U A).Qiso := by
  refine (qiso_aug (derivedDiagram U A) ?_).comp ?_
  · exact Cube.acyclic_opens U (derivedOpens A) h (fun _ _ => A.cart_sup ..) A.vanishes_bot
  · change (A.topRes (inter U ∅)).Qiso
    rw [inter_empty]
    exact A.topRes_qiso

variable {U A}

lemma derivedAug_nat (u : A.Arrow B) (h : Over U V u.base) :
    ((Cube.punctBase ι).cohNat (derivedMap u h)).comp (derivedAug U A) =
      (derivedAug V B).comp u.rg := by
  erw [derivedAug, derivedAug, ← Cx.Hom.comp_assoc, aug_nat]
  rfl

end

variable (F : AbSh (TopSite X)) {G : AbSh (TopSite Y)}


def compareNat : Cx.NatX (diag U F) (derivedDiagram U (F.single 0)) where
  app _ := F.fromSectionsOn 0 (.id _)
  naturality f := by
    have e := (AbSh.Arrow.id F).fromSectionsOn (.ofHom
      ((TopSite X).yonMap (homOfLE (anti_inter U (Cube.subset f.unop))))) 0 (.id _)
    erw [CxSh.Arrow.id_onCochains_ofHom] at e
    exact e

structure Good : Prop where
  cover : (⨆ i, U i) = ⊤
  acyclic (s : Finset ι) (hs : s.Nonempty) : F.AcyclicOn (chart U s)

variable {U V F}

def secMap (u : F.Arrow G) (h : Over U V u.base) (s : Finset ι) :
    Sec U F s →+ Sec V G s :=
  u.onSection (u.base.pieceLE (h.inter s))

def diagMap (u : F.Arrow G) (h : Over U V u.base) :
    Cx.NatX (diag U F) (diag V G) where
  app s := Cx.single.map 0 (secMap u h s.unop.unop)
  naturality _ := rfl

lemma compareNat_nat (u : F.Arrow G) (h : Over U V u.base) :
    (derivedMap (u.single 0) h).comp (compareNat U F) =
      (compareNat V G).comp (diagMap u h) := by
  ext s : 1
  exact u.fromSectionsOn (u.base.pieceLE (h.inter _)) 0 (.id _)


variable [LinearOrder ι] [Fintype ι] (U F)

/-- Finite ordered Čech complex of sections. -/
abbrev cech := (Cube.punctBase ι).coh (diag U F)

def compare : cech U F ⟶ₖ (Cube.punctBase ι).coh (derivedDiagram U (F.single 0)) :=
  (Cube.punctBase ι).cohNat (compareNat U F)

variable {U F}

def map (u : F.Arrow G) (h : Over U V u.base) : cech U F ⟶ₖ cech V G :=
  (Cube.punctBase ι).cohNat (diagMap u h)

lemma compare_nat (u : F.Arrow G) (h : Over U V u.base) :
    ((Cube.punctBase ι).cohNat (derivedMap (u.single 0) h)).comp (compare U F) =
      (compare V G).comp (map u h) := by
  rw [map, compare, compare, ← Cell.cohNat_comp, ← Cell.cohNat_comp, compareNat_nat]

namespace Good
variable (hf : Good U F) (hg : Good V G)

include hf in
lemma qiso_compare : (compare U F).Qiso := by
  refine Cell.qiso_cohNat _ fun s =>
    (F.qiso_fromSectionsOn_iff (.id _)).mpr ⟨hf.acyclic _ s.2, bijective_id⟩

/-- The natural Čech–sheaf cohomology identification. -/
def equiv (n : ℤ) : (cech U F).H n ≃+ F.H n :=
  (AddEquiv.ofBijective _ (hf.qiso_compare n)).trans
    (AddEquiv.ofBijective _ (qiso_derivedAug U _ hf.cover n)).symm

lemma derivedAug_equiv {n : ℤ} (x) :
    (derivedAug U (F.single 0)).H n (hf.equiv n x) = (compare U F).H n x :=
  (AddEquiv.ofBijective _ (qiso_derivedAug U (F.single 0) hf.cover n)).apply_symm_apply
    ((compare U F).H n x)


lemma equiv_nat (u : F.Arrow G) (h : Over U V u.base) {n : ℤ} (x) :
    u.H n (hf.equiv n x) = hg.equiv n ((map u h).H n x) := by
  apply (qiso_derivedAug V (G.single 0) hg.cover n).injective
  have e := Cx.Hom.congr_H (derivedAug_nat (u.single 0) h).symm (hf.equiv n x)
  simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply, derivedAug_equiv] at e
  rw [derivedAug_equiv]
  refine e.trans ?_
  simpa only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] using
    Cx.Hom.congr_H (compare_nat u h) x

end Good

/-! ## Coordinates -/

variable (U F)

def coord (n : ℤ) (s : Finset ι) (hs : s.Nonempty) : (cech U F).E n →+ Sec U F s where
  toFun x := Cx.single.val (x.val ⟨op s, hs⟩ 0)
  map_zero' := rfl
  map_add' _ _ := rfl

variable {U F} {n : ℤ}

lemma ext {x y : (cech U F).E n}
    (h : ∀ (s : Finset ι) (hs : s.Nonempty), (s.card : ℤ) - 1 = n →
      coord U F n s hs x = coord U F n s hs y) : x = y := by
  apply Cell.Cochain.ext
  rintro ⟨⟨s⟩,hs⟩ q
  by_cases he : q = 0
  · subst q
    by_cases hn : (s.card : ℤ) - 1 = n
    · exact Cx.single.ext (h s hs hn)
    rw [x.supp, y.supp] <;> simpa using hn
  · exact (Cx.single.subsingleton he).elim ..


set_option backward.isDefEq.respectTransparency false in
lemma coord_surjective {s : Finset ι} (hs : s.Nonempty)
    (hn : (s.card : ℤ) - 1 = n) : Surjective (coord U F n s hs) := by
  rintro z
  refine ⟨⟨fun t q => if h : t.1.unop = s ∧ q = 0 then ?_ else 0, ?_⟩, ?_⟩
  · obtain ⟨rfl,rfl⟩ := h
    exact Cx.single.mk 0 z
  · intro t q hne
    rw [dite_eq_right]
    rintro ⟨rfl,rfl⟩
    exact hne (by simpa using hn)
  · dsimp only [coord, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    erw [dite_eq_left ⟨rfl,rfl⟩]
    rfl

abbrev dim (ι : Type) : ℤ := (Nat.card ι : ℤ) - 1

variable (U F)

lemma high (hn : dim ι < n) : Subsingleton ((cech U F).E n) := by
  constructor
  intro x y
  refine ext fun s _ h => False.elim ?_
  have := s.card_le_univ
  rw [dim, Nat.card_eq_fintype_card] at hn
  omega



lemma cycle_dim (x : (cech U F).E (dim ι)) : (cech U F).Cycle x :=
  (high U F (show dim ι < dim ι + 1 by omega)).elim ..

section
variable [Nonempty ι]

/-- The top term identifies with sections over the full intersection. -/
def topCoord : (cech U F).E (dim ι) ≃+ Sec U F Finset.univ :=
  AddEquiv.ofBijective (coord U F (dim ι) Finset.univ Finset.univ_nonempty)
    ⟨fun _ _ e => ext fun s _ h => by
      simp only [dim, Nat.card_eq_fintype_card, sub_left_inj, Int.natCast_inj,
        Finset.card_eq_iff_eq_univ] at h
      subst s
      exact e,
     coord_surjective _ (by simp [dim])⟩

variable {U F}

namespace Good
variable (hf : Good U F) (hg : Good V G)

/-- Class map to top sheaf cohomology from sections on full intersection. -/
def residue : Sec U F Finset.univ →+ F.H (dim ι) where
  toFun s := hf.equiv _ ((cech U F).cl ((topCoord U F).symm s))
  map_zero' := by rw [map_zero, Cx.cl_zero, map_zero]
  map_add' _ _ := by rw [map_add, Cx.cl_add (cycle_dim ..) (cycle_dim ..), map_add]

lemma residue_topCoord (x) :
    hf.residue (topCoord U F x) = hf.equiv _ ((cech U F).cl x) := by
  simp [residue]

lemma residue_surjective : Surjective hf.residue := by
  intro y
  obtain ⟨y,rfl⟩ := (hf.equiv _).surjective y
  obtain ⟨x,_,rfl⟩ := (cech U F).cl_surj y
  exact ⟨_,hf.residue_topCoord x⟩


lemma residue_nat (u : F.Arrow G) (h : Over U V u.base) (s) :
    u.H (dim ι) (hf.residue s) = hg.residue (secMap u h Finset.univ s) := by
  obtain ⟨x,rfl⟩ := (topCoord U F).surjective s
  rw [residue_topCoord, equiv_nat hf hg u h, Cx.Hom.H_cl _ (cycle_dim ..),
    ← residue_topCoord]
  rfl

variable {R : Type*} [Ring R] [F.Scalar R]

lemma residue_smul (r : R) (s) :
    hf.residue (r • s) = r • hf.residue s := by
  rw [← F.smulMap_H, ← AbSh.Hom.arrow_H]
  exact (residue_nat hf hf (F.smulMap r).arrow (fun _ => le_rfl) s).symm

variable (R)

def residueLinear : Sec U F Finset.univ →ₗ[R] F.H (dim ι) :=
  ⟨hf.residue, fun r s => hf.residue_smul r s⟩

end Good
end

/-! ## Endomorphisms via a single open -/

def grow (i : ι) : Cube ι ⥤ Cube ι where
  obj s := op (insert i s.unop)
  map f := Cube.face (Finset.insert_subset_insert i (Cube.subset f))

abbrev diagGrow (i : ι) := (grow i).op ⋙ diag U F

def restrictGrowAux (P : (Cube ι)ᵒᵖ ⥤ Cx.{u}) (i : ι) :
    Cx.NatX P ((grow i).op ⋙ P) where
  app _ := P.map (Cube.face (Finset.subset_insert i _)).op
  naturality f := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    change P.map _ ≫ P.map _ = P.map _ ≫ P.map _
    erw [← P.map_comp, ← P.map_comp]
    congr 1

def restrictGrow (i : ι) : Cx.NatX (diag U F) (diagGrow U F i) :=
  restrictGrowAux (diag U F) i

lemma vanish_grow (i : ι) (hn : n ≠ 0) :
    Subsingleton (((Cube.punctBase ι).coh (diagGrow U F i)).H n) := by
  have : Subsingleton (((diagGrow U F i).obj (op Cube.empty)).E n) :=
    Cx.single.subsingleton hn
  refine (qiso_aug (diagGrow U F i) (Cube.acyclic_axis _ i ?_) n).2.subsingleton
  intro a
  have : IsIso ((grow i).map ((Cube.hinge i).app a)) := by
    refine ⟨Cube.face ?_, Subsingleton.elim .., Subsingleton.elim ..⟩
    simp [grow, Cube.upper, Finset.cons_eq_insert]
  exact Cx.iso_qiso (asIso ((diag U F).map ((grow i).map ((Cube.hinge i).app a)).op))

/-- A family of maps out of localized sections. -/
structure Along (i : ι) where
  back (s : Finset ι) : Sec U F (insert i s) →+ Sec U F s
  compat {s t : Finset ι} (h : s ⊆ t) (z) :
    res U F h (back s z) =
      back t (res U F (Finset.insert_subset_insert i h) z)

namespace Along
variable {U F} {i : ι} (g : Along U F i)

def backNat : Cx.NatX (diagGrow U F i) (diag U F) where
  app s := Cx.single.map 0 (g.back s.unop.unop)
  naturality f := by
    ext n z : 2
    exact Cx.single.ext (g.compat (Cube.subset f.unop) _)

/-- The induced Čech endomorphism, factoring through localization. -/
def endo : cech U F ⟶ₖ cech U F :=
  ((Cube.punctBase ι).cohNat g.backNat).comp
    ((Cube.punctBase ι).cohNat (restrictGrow U F i))

lemma coord_endo (s : Finset ι) (hs : s.Nonempty) (x : (cech U F).E n) :
    coord U F n s hs (g.endo.f n x) =
      g.back s (res U F (Finset.subset_insert i s) (coord U F n s hs x)) := rfl

/-- Acts trivially in nonzero degree. -/
lemma endo_H (hn : n ≠ 0) (x) : g.endo.H n x = 0 := by
  rw [endo, Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  exact (congrArg _ ((vanish_grow U F i hn).elim _ 0)).trans (map_zero _)

end Along

end QC.Cech
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison and finiteness interfaces

In namespace `QC`:

* Assembly node `CohFinite`. Use `h := CohFinite.projective f` (for `f`
  projective over affine Noetherian); `h.finite_H`, `h.sections`.
  For hypercohomology use `h.terms` (bounded; terms admit compatible
  finitely presented actions), `h.cohom` (bounded cohomology sheaves;
  these admit such actions), or `h.cut` (for stupid truncations). Note
  universe parameter for module coefficients: in case of ambiguity
  specify e.g. `CohFinite.projective.{0}`.
* `FlatComparison` for flat base change on hypercohomology.
  `Comparison` also covers derived base change, by allowing a general
  dévissage predicate instead of HBC. Similar API (`terms`, `cohom`,
  `cut`; `module` and `sections` in flat case).
  Cotopos maps input as `w : (f.pullCx C).Hom D`; this is defeq
  `arrow.hom` of an arrow. Use `w.termMap i` / `w.hCohMap i` with
  `MatchPull` (witnessing module pullback on terms / cohomology sheaves
  plus a condition on source modules).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function


universe u v

section General

variable {S T : Site.{0}} {f : Geom T S}
variable {R : RingSh S} {L : RingSh T}
variable {A B : Type*} [CommRing A] [CommRing B]

variable {C : CxSh.{0,u} S} {D : CxSh.{0,v} T}

namespace QC

namespace FiniteFor

variable {α : A →+* R.Sections} {Q : ModSh.{0,_,u} R → Prop}
variable (h : FiniteFor α Q)
include h

lemma sections {M} (hm : Q M) :
    letI := Module.compHom M.Sections α
    Module.Finite A M.Sections :=
  letI := Module.compHom M.Sections α
  letI := M.scalar α
  have := h.finite_H hm 0
  Module.Finite.equiv (M.hZeroLinear α).symm

end FiniteFor

open CxSh.Arrow (ofHom)

end QC

end General

/-! ### Projective cohomology finiteness goal -/

open CategoryTheory AlgebraicGeometry

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_LaurentCover
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_one _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.cx_val_f _root_.OAI.NumberTheory.Transcendence.CDGA.Hom.id_cx _root_.OAI.NumberTheory.Transcendence.CDGA.coe_cup _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_add _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_const_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_d _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_mul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_neg _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_nsmul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_one _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_smul _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sub _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_sum _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zero _root_.OAI.NumberTheory.Transcendence.CDGA.cx_val_zsmul _root_.OAI.NumberTheory.Transcendence.CDGA.only.d _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.ofSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_comp _root_.OAI.NumberTheory.Transcendence.CDGA.only.toSingle_f _root_.OAI.NumberTheory.Transcendence.CDGA.singleMap_f _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.f_val_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapQuot_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_ker _root_.OAI.NumberTheory.Transcendence.Cx.Hom.mem_range _root_.OAI.NumberTheory.Transcendence.Cx.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.Cx.Hom.toFiber_f_apply _root_.OAI.NumberTheory.Transcendence.Cx.Hom.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descLeft_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.descRight_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.mapQuot_π _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_codRestrict _root_.OAI.NumberTheory.Transcendence.Cx.Pairing.val_restrict _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.bot_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.desc_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iInf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.iSup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.inf_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_comap _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_map _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.mem_submodule _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.projection_π_apply _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.reindex_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sub_val _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.sup_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.top_obj _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_d _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_mem _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_reindex _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.val_sub _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_f _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_eq_zero _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_smul _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.π_val _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.powMap_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.powMul_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sectionOfReg_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_global _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_global _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Laurent coefficient models

This file performs a Čech calculation for an abstract class of sheaves,
capturing both the algebraic and analytic projective-space twist examples.
The common feature is the description of sections on intersections by
Laurent coefficients, with explicit control of negative powers. See
`QC.LaurentCover` for the data, and `stdBasis`, `negBasis`, `finite`,
`vanish`, `compare` for the results. We do not need to explicitly sum
potentially infinite series when calculating cohomology. Instead, one
variable at a time, we project onto the terms with strictly negative
exponent in that variable. This endomorphism acts by 1 on positive
cohomology because the complementary projection factors through
restriction to a chart.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function


namespace QC
open Cech

namespace Exp

variable {ι : Type} [Fintype ι] {d : ℤ}

instance instCoeFunForallInt : CoeFun (Exp ι d) (fun _ => ι → ℤ) := ⟨val⟩

/-- Extending over the chart indexed by `s`. -/
def Allowed (s : Finset ι) (e : Exp ι d) : Prop := ∀ i ∉ s, 0 ≤ e i

lemma Allowed.mono {s t : Finset ι} {e : Exp ι d} (h : Allowed s e) (hst : s ⊆ t) : Allowed t e :=
  fun i hi => h i fun his => hi (hst his)

/-- Extending globally (when there is at least one vertex). -/
def Std (e : Exp ι d) : Prop := ∀ i, Allowed {i} e

/-- All exponents strictly negative. -/
def Neg (e : Exp ι d) : Prop := ∀ i, e i < 0

lemma std {e : Exp ι d} (h : ∀ i, 0 ≤ e i) : Std e := fun _ i _ => h i

lemma eq_d [Subsingleton ι] (e : Exp ι d) (i : ι) : e i = d := by
  exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ h =>
    (h (Subsingleton.elim ..)).elim)).symm.trans e.sum


lemma Std.nn [Nontrivial ι] {e : Exp ι d} (h : Std e) (i : ι) : 0 ≤ e i := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact h j i (by simpa using Ne.symm hj)

lemma Std.nn_of {e : Exp ι d} (h : Std e) (hd : 0 ≤ d) (i : ι) : 0 ≤ e i := by
  cases subsingleton_or_nontrivial ι
  · rwa [eq_d]
  · exact h.nn i

lemma Std.nonneg [Nontrivial ι] {e : Exp ι d} (h : Std e) : 0 ≤ d :=
  e.sum ▸ Finset.sum_nonneg (fun i _ => h.nn i)

lemma Neg.le {e : Exp ι d} (h : Neg e) : d ≤ -(Nat.card ι : ℤ) := by
  simpa [e.sum] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => show e i ≤ -1 from Int.le_sub_one_of_lt (h i))

lemma finite_of_bounded (P : Exp ι d → Prop) (l u : ℤ)
    (h : ∀ e, P e → ∀ i, e.val i ∈ Finset.Icc l u) :
    Finite {e // P e} :=
  Finite.of_injective
    (β := ι → Finset.Icc l u) (fun e i => ⟨e.val i, h _ e.prop i⟩)
    (fun _ _ h => Subtype.ext (Exp.ext (funext fun i => congrArg Subtype.val (congrFun h i))))


abbrev StdIndex (ι : Type) [Fintype ι] (d : ℤ) := {e : Exp ι d // e.Std}

instance instFiniteStdIndex : Finite (StdIndex ι d) := by
  cases subsingleton_or_nontrivial ι
  · exact finite_of_bounded _ d d fun e _ i => by simp [eq_d]
  · exact finite_of_bounded _ 0 d fun e he i =>
      Finset.mem_Icc.mpr ⟨he.nn i,
        (Finset.single_le_sum (fun j _ => he.nn j) (Finset.mem_univ i)).trans_eq e.sum⟩

abbrev NegIndex (ι : Type) [Fintype ι] (d : ℤ) := {e : Exp ι d // e.Neg}

instance instFiniteNegIndex : Finite (NegIndex ι d) := by
  refine finite_of_bounded _ d 0 fun e he i =>
    Finset.mem_Icc.mpr ⟨?_,(he i).le⟩
  have := Finset.single_le_sum (fun j _ => neg_nonneg.mpr (he j).le) (Finset.mem_univ i)
  simpa [e.sum] using this

end Exp

variable {ι X : Type} [Fintype ι] [TopologicalSpace X]

namespace Cech
variable (U : ι → Opens X) (F : AbSh (TopSite X))

abbrev Full := Sec U F Finset.univ

def restrict (s : Finset ι) : Sec U F s →+ Full U F :=
  res U F (Finset.subset_univ s)

omit [Fintype ι] in
def fromGlobal (s : Finset ι) : F.Sections →+ Sec U F s :=
  F.res (show (chart U s).Hom (Sh.const _ Unit) from
    ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const _ () _⟩)

lemma restrict_res {s t : Finset ι} (h : s ⊆ t) (x) :
    restrict U F t (res U F h x) = restrict U F s x := rfl

lemma restrict_fromGlobal (s : Finset ι) (x) :
    restrict U F s (fromGlobal U F s x) = fromGlobal U F Finset.univ x := rfl

variable {U F} (hc : (⨆ i, U i) = ⊤)
  (hi : ∀ s : Finset ι, s.Nonempty → Injective (restrict U F s))

include hc
omit [Fintype ι] in
lemma exists_chart (x : X) : ∃ i, x ∈ inter U {i} := by
  simp [← Opens.mem_iSup, hc]

include hi

lemma fromGlobal_injective : Injective (fromGlobal U F Finset.univ) := by
  intro z w h
  ext x
  obtain ⟨i,hx⟩ := exists_chart hc x
  have e : fromGlobal U F {i} z = fromGlobal U F {i} w :=
    hi _ (Finset.singleton_nonempty _) h
  exact congrArg (fun s => s x ⟨hx⟩) e


lemma fromGlobal_glue (z : Full U F)
    (hz : ∀ i, ∃ s, restrict U F {i} s = z) :
    ∃ t, fromGlobal U F Finset.univ t = z := by
  classical
  choose s hs using hz
  have eq (i j : ι) (x : X) (hx hy) : s i x hx = s j x hy := by
    have hx' : x ∈ inter U {i,j} := by
      have hx' := hx.down
      have hy' := hy.down
      simp [mem_inter] at hx' hy' ⊢
      exact ⟨hx',hy'⟩
    have e : res U F (show {i} ⊆ ({i,j} : Finset ι) by simp) (s i) =
        res U F (show {j} ⊆ ({i,j} : Finset ι) by simp) (s j) := by
      apply hi _ (by simp)
      rw [restrict_res, restrict_res, hs, hs]
    exact congrArg (fun a => a x ⟨hx'⟩) e
  choose k hk using exists_chart hc
  let t (x : X) := s (k x) x ⟨hk x⟩
  have ht (x : X) : F.sheets.RegAt x t := by
    refine ⟨_,hk x,?_⟩
    have e : (s (k x)).app = fun y _ => t y :=
      funext fun _ => funext fun _ => eq ..
    erw [← e]
    exact Sheets.Hom.good _
  refine ⟨⟨fun x _ => t x, fun _ _ _ => Sheets.RegOn.good (fun x _ => ht x)⟩,?_⟩
  ext x hx
  exact congrArg (fun a => a x hx) (hs (k x))


lemma restrict_injective (s : Finset ι) : Injective (restrict U F s) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · intro z w h
    ext x
    obtain ⟨i,hx⟩ := exists_chart hc x
    have e : res U F (Finset.empty_subset {i}) z = res U F (Finset.empty_subset {i}) w := by
      apply hi _ (Finset.singleton_nonempty _)
      rw [restrict_res, restrict_res]
      exact h
    exact congrArg (fun s => s x ⟨hx⟩) e
  · exact hi s hs

end Cech

open scoped Classical

/-- Laurent coefficient model.

`U` is a good cover for `F`; the key injectivity assumptions are
on restriction from each chart to the full intersection, and on
`coeff`, a system of linear coordinates for sections on that intersection.
The coordinates are indexed by homogeneous exponent tuples. We have
sections giving the unit vectors. The range of the coordinate map
need not be all functions on the index set; we require that it is
stable under projection onto nonnegative powers of each variable.
Finally, on the chart where some variables are inverted, the sections
are precisely those with no negative powers of the other variables. -/
structure LaurentCover (U : ι → Opens X) (F : AbSh (TopSite X))
    (A : Type*) [CommRing A] [F.Scalar A] (d : ℤ) where
  good : Good U F
  inj (s : Finset ι) (hs : s.Nonempty) : Injective (restrict U F s)
  coeff : Full U F →ₗ[A] (Exp ι d → A)
  injective : Injective coeff
  mono : Exp ι d → Full U F
  coeff_mono (e e') : coeff (mono e) e' = if e' = e then 1 else 0
  positive (i : ι) (z) : ∃ w, ∀ e, coeff w e = if 0 ≤ e i then coeff z e else 0

  range_iff (s : Finset ι) (hs : s.Nonempty) (z) :
    (∃ w, restrict U F s w = z) ↔ ∀ e, coeff z e ≠ 0 → Exp.Allowed s e

namespace LaurentCover
variable {U : ι → Opens X} {F : AbSh (TopSite X)}
  {A : Type*} [CommRing A] [F.Scalar A] {d : ℤ} (L : LaurentCover U F A d)

lemma allowed {s : Finset ι} (hs : s.Nonempty) (w : Sec U F s) :
    ∀ e, L.coeff (restrict U F s w) e ≠ 0 → Exp.Allowed s e :=
  (L.range_iff s hs _).mp ⟨_,rfl⟩

lemma range_global_iff (z) :
    (∃ t, fromGlobal U F Finset.univ t = z) ↔ ∀ e, L.coeff z e ≠ 0 → e.Std := by
  constructor
  · rintro ⟨t,rfl⟩ e h i
    rw [← restrict_fromGlobal U F {i}] at h
    exact L.allowed (Finset.singleton_nonempty i) _ e h
  · intro h
    exact fromGlobal_glue L.good.cover L.inj z fun i =>
      (L.range_iff _ (Finset.singleton_nonempty i) z).mpr fun e he => h e he i

/-- A monomial of standard exponent extends globally. -/
lemma global_mono (e : Exp.StdIndex ι d) :
    ∃ t, fromGlobal U F Finset.univ t = L.mono e := by
  refine (L.range_global_iff _).mpr fun j h => ?_
  by_cases hj : j = e.val
  · exact hj.symm ▸ e.prop
  · simp [L.coeff_mono, hj] at h


lemma surjective_of_units {J V : Type*} [Finite J] [AddCommGroup V] [Module A V]
    (f : V →ₗ[A] (J → A))
    (h : ∀ i, ∃ x, ∀ j, f x j = if j = i then 1 else 0) : Surjective f := by
  let := Fintype.ofFinite J
  choose x hx using h
  intro y
  exact ⟨∑ i, y i • x i, by ext; simp [Finset.sum_apply, hx]⟩

def stdCoeff : F.Sections →ₗ[A] (Exp.StdIndex ι d → A) where
  toFun z e := L.coeff (fromGlobal U F Finset.univ z) e
  map_add' _ _ := by rw [map_add, map_add]; rfl
  map_smul' r z := by
    have h : fromGlobal U F Finset.univ (r • z) = r • fromGlobal U F Finset.univ z := rfl
    rw [h, map_smul]
    rfl

lemma stdCoeff_bijective : Bijective L.stdCoeff := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply fromGlobal_injective L.good.cover L.inj
    rw [map_zero]
    apply L.injective
    rw [map_zero]
    ext e
    change _ = 0
    by_contra he
    exact he (congrFun hx ⟨e,(L.range_global_iff _).mp ⟨_,rfl⟩ e he⟩)
  · refine surjective_of_units _ fun i => ?_
    obtain ⟨t,ht⟩ := L.global_mono i
    refine ⟨t,fun j => ?_⟩
    change L.coeff (fromGlobal U F Finset.univ t) j = _
    rw [ht, L.coeff_mono]
    simp [← Subtype.ext_iff]


def stdBasis : Module.Basis (Exp.StdIndex ι d) A F.Sections :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective _ L.stdCoeff_bijective)

lemma std_repr (z) (i) :
    L.stdBasis.repr z i = L.coeff (fromGlobal U F Finset.univ z) i :=
  Module.Basis.ofEquivFun_repr_apply _ z i

lemma std_restrict (i) :
    fromGlobal U F Finset.univ (L.stdBasis i) = L.mono i := by
  obtain ⟨t,ht⟩ := L.global_mono i
  rw [← ht]
  congr 1
  apply L.stdBasis.repr.injective
  ext j
  rw [Module.Basis.repr_self, L.std_repr, ht, L.coeff_mono]
  simp [← Subtype.ext_iff, Finsupp.single_apply, eq_comm]


variable [LinearOrder ι]

lemma exists_back (i : ι) (s : Finset ι) (w : Sec U F (insert i s)) :
    ∃ v, ∀ e, L.coeff (restrict U F s v) e =
      if 0 ≤ e i then L.coeff (restrict U F (insert i s) w) e else 0 := by
  obtain ⟨z,hz⟩ := L.positive i (restrict U F (insert i s) w)
  have h (e) (he : L.coeff z e ≠ 0) : Exp.Allowed s e := by
    rw [hz] at he
    split at he
    next hi =>
      intro j hj
      by_cases hji : j = i
      · exact hji ▸ hi
      · exact L.allowed (Finset.insert_nonempty ..) w e he j (by simp [hji,hj])
    next => exact (he rfl).elim
  have : ∃ v, restrict U F s v = z := by
    rcases s.eq_empty_or_nonempty with rfl|hs
    · obtain ⟨t,rfl⟩ := (L.range_global_iff z).mpr
        (fun e he _ => (h e he).mono (Finset.empty_subset _))
      exact ⟨_,restrict_fromGlobal U F _ t⟩
    · exact (L.range_iff s hs z).mpr h
  obtain ⟨v,rfl⟩ := this
  exact ⟨v,hz⟩

omit [LinearOrder ι] in
lemma ext {s : Finset ι} {x y}
    (h : ∀ e, L.coeff (restrict U F s x) e = L.coeff (restrict U F s y) e) :
    x = y :=
  restrict_injective L.good.cover L.inj _ (L.injective (funext h))


def back (i : ι) (s : Finset ι) : Sec U F (insert i s) →+ Sec U F s where
  toFun w := (L.exists_back i s w).choose
  map_zero' := L.ext fun e => by rw [(L.exists_back ..).choose_spec]; simp
  map_add' _ _ := L.ext fun e => by
    rw [(L.exists_back ..).choose_spec, map_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply,
      (L.exists_back ..).choose_spec, (L.exists_back ..).choose_spec]
    split
    · rfl
    · rw [add_zero]

lemma coeff_back (i : ι) (s : Finset ι) (w) (e) :
    L.coeff (restrict U F s (L.back i s w)) e =
      if 0 ≤ e i then L.coeff (restrict U F (insert i s) w) e else 0 :=
  (L.exists_back i s w).choose_spec e

def along (i : ι) : Along U F i where
  back := L.back i
  compat _ _ := L.ext fun e => by rw [restrict_res, coeff_back, coeff_back, restrict_res]

def coeffAt (n : ℤ) (s : Finset ι) (hs : s.Nonempty) (e : Exp ι d) :
    (cech U F).E n →+ A where
  toFun x := L.coeff (restrict U F s (coord U F n s hs x)) e
  map_zero' := by simp
  map_add' _ _ := by simp

lemma coeffAt_endo (i : ι) (n : ℤ) (s : Finset ι) (hs : s.Nonempty) (e : Exp ι d) (x) :
    L.coeffAt n s hs e ((L.along i).endo.f n x) =
      if 0 ≤ e i then L.coeffAt n s hs e x else 0 := by
  dsimp only [coeffAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Along.coord_endo]
  dsimp only [along]
  rw [coeff_back, restrict_res]


lemma exists_trim (t : Finset ι) :
    ∃ p : cech U F ⟶ₖ cech U F, (∀ n, n ≠ 0 → ∀ x, p.H n x = x) ∧
      ∀ n s hs e x, L.coeffAt n s hs e (p.f n x) =
        if ∀ i ∈ t, e.val i < 0 then L.coeffAt n s hs e x else 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨.id _, by simp, by simp⟩
  | @insert i t _ ih =>
    obtain ⟨p,hp,ep⟩ := ih
    refine ⟨p - (L.along i).endo.comp p, fun n hn x => ?_, ?_⟩
    · simp [hp n hn, Along.endo_H _ hn]
    · intro n s hs e x
      by_cases h : 0 ≤ e i
      · simp [L.coeffAt_endo, h, not_lt.mpr h]
      · simp [L.coeffAt_endo, h, lt_of_not_ge h, ep]


/-- Project away all but the all-negative terms. -/
def trim := (L.exists_trim Finset.univ).choose

variable {n : ℤ}

lemma trim_H (hn : n ≠ 0) (x) : L.trim.H n x = x :=
  (L.exists_trim _).choose_spec.1 n hn x

lemma coeffAt_trim (s : Finset ι) (hs : s.Nonempty) (e : Exp ι d) (x) :
    L.coeffAt n s hs e (L.trim.f n x) =
      if e.Neg then L.coeffAt n s hs e x else 0 := by
  rw [trim, (L.exists_trim _).choose_spec.2]
  exact if_congr (by simp [Exp.Neg]) rfl rfl

lemma trim_zero (hn : n ≠ dim ι) (x) : L.trim.f n x = 0 := by
  refine Cech.ext fun s hs h => L.ext fun e => ?_
  change L.coeffAt n s hs e (L.trim.f n x) = L.coeffAt n s hs e 0
  rw [coeffAt_trim, map_zero]
  split
  next he =>
    by_contra hne
    have ha := L.allowed hs (coord U F n s hs x) e hne
    have hall : s = Finset.univ :=
      Finset.eq_univ_of_forall fun i => by_contradiction fun hi => (he i).not_ge (ha i hi)
    exact hn (by rw [← h, hall]; simp [dim])
  next => rfl


include L in
lemma vanish_mid (h₀ : n ≠ 0) (hn : n ≠ dim ι) : Subsingleton (F.H n) := by
  have h (y : (cech U F).H n) : y = 0 := by
    obtain ⟨x,hx,rfl⟩ := (cech U F).cl_surj y
    rw [← L.trim_H h₀ ((cech U F).cl x), Cx.Hom.H_cl _ hx, L.trim_zero hn, Cx.cl_zero]
  have : Subsingleton ((cech U F).H n) := ⟨fun x y => by rw [h x, h y]⟩
  exact (L.good.equiv n).surjective.subsingleton

section Top

variable [Nontrivial ι]

omit [LinearOrder ι] in
lemma dim_pos : 0 < dim ι := by
  rw [dim, Nat.card_eq_fintype_card]
  have := Fintype.one_lt_card (α := ι)
  omega

lemma cl_zero_iff (x : (cech U F).E (dim ι)) :
    (cech U F).cl x = 0 ↔ L.trim.f _ x = 0 := by
  constructor
  · intro h
    rw [Cx.cl_eq_zero (cycle_dim ..)] at h
    obtain ⟨y,rfl⟩ := h
    rw [← L.trim.comm, L.trim_zero (by omega), map_zero]
  · intro h
    rw [← L.trim_H dim_pos.ne' ((cech U F).cl x), Cx.Hom.H_cl _ (cycle_dim ..), h, Cx.cl_zero]


lemma coeff_top_trim (e : Exp ι d) (x) :
    L.coeff (topCoord U F (L.trim.f _ x)) e =
      if e.Neg then L.coeff (topCoord U F x) e else 0 :=
  L.coeffAt_trim _ Finset.univ_nonempty e x

/-- Top cohomology detects exactly the all-negative terms. -/
lemma residue_zero_iff (z) :
    L.good.residue z = 0 ↔ ∀ e : Exp.NegIndex ι d, L.coeff z e = 0 := by
  obtain ⟨x,rfl⟩ := (topCoord U F).surjective z
  rw [L.good.residue_topCoord, map_eq_zero_iff _ (L.good.equiv _).injective, L.cl_zero_iff]
  constructor
  · intro h e
    have := L.coeff_top_trim e x
    rwa [ite_eq_left e.prop, h, map_zero, map_zero, Pi.zero_apply, eq_comm] at this
  · intro h
    apply (topCoord U F).injective
    apply L.injective
    ext e
    rw [L.coeff_top_trim, map_zero, map_zero, Pi.zero_apply]
    split
    next he => exact h ⟨e,he⟩
    next => rfl


def negCoeff : Full U F →ₗ[A] (Exp.NegIndex ι d → A) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp L.coeff

omit [LinearOrder ι] [Nontrivial ι] in
lemma negCoeff_surjective : Surjective L.negCoeff := by
  refine surjective_of_units _ fun i => ⟨L.mono i,fun j => ?_⟩
  change L.coeff (L.mono i) j = _
  rw [L.coeff_mono]
  simp [← Subtype.ext_iff]

lemma ker_residueLinear :
    (L.good.residueLinear A).ker = L.negCoeff.ker := by
  ext z
  exact (L.residue_zero_iff z).trans funext_iff.symm

def negBasis : Module.Basis (Exp.NegIndex ι d) A (F.H (dim ι)) :=
  Module.Basis.ofEquivFun <|
    ((L.good.residueLinear A).quotKerEquivOfSurjective L.good.residue_surjective).symm.trans <|
      (Submodule.quotEquivOfEq _ _ L.ker_residueLinear).trans
        (L.negCoeff.quotKerEquivOfSurjective L.negCoeff_surjective)

lemma neg_repr (z) (i) :
    L.negBasis.repr (L.good.residue z) i = L.coeff z i := by
  change L.negBasis.repr (L.good.residueLinear A z) i = _
  rw [negBasis, Module.Basis.ofEquivFun_repr_apply, LinearEquiv.trans_apply]
  let f := L.good.residueLinear A
  let g := (Submodule.quotEquivOfEq f.ker _ L.ker_residueLinear).trans
    (L.negCoeff.quotKerEquivOfSurjective L.negCoeff_surjective)
  have hf : Function.Surjective f := L.good.residue_surjective
  calc
    _ = g (Submodule.Quotient.mk z) i :=
      congrArg (fun u => g u i) (LinearMap.quotKerEquivOfSurjective_symm_apply f hf z)
    _ = _ := by
      dsimp only [g, LinearEquiv.trans_apply]
      rw [Submodule.quotEquivOfEq_mk]
      rfl

lemma negBasis_apply (i) :
    L.negBasis i = L.good.residue (L.mono i) := by
  apply L.negBasis.repr.injective
  ext j
  rw [Module.Basis.repr_self, L.neg_repr, L.coeff_mono]
  simp [← Subtype.ext_iff, Finsupp.single_apply, eq_comm]

end Top

variable [Nonempty ι]

omit [LinearOrder ι] in
lemma nontrivial_of_dim_ne (h : dim ι ≠ 0) : Nontrivial ι := by
  refine Fintype.one_lt_card_iff_nontrivial.mp ?_
  rw [dim, Nat.card_eq_fintype_card] at h
  have := Fintype.card_pos (α := ι)
  omega

include L

lemma finite (n : ℤ) : Module.Finite A (F.H n) := by
  by_cases h₀ : n = 0
  · subst n
    exact Module.Finite.of_basis (L.stdBasis.map (F.hZeroLinear A))
  by_cases hn : n = dim ι
  · subst n
    have := nontrivial_of_dim_ne h₀
    exact Module.Finite.of_basis L.negBasis
  have := L.vanish_mid h₀ hn
  infer_instance

lemma vanish (h₀ : n = 0 → d < 0)
    (hn : n = dim ι → -(Nat.card ι : ℤ) < d) : Subsingleton (F.H n) := by
  by_cases h : n = 0
  · subst n
    have hdim : dim ι ≠ 0 := by unfold dim at *; omega
    have := nontrivial_of_dim_ne hdim
    have : IsEmpty (Exp.StdIndex ι d) :=
      ⟨fun e => (h₀ rfl).not_ge e.prop.nonneg⟩
    exact (L.stdBasis.map (F.hZeroLinear A)).equivFun.injective.subsingleton
  by_cases h' : n = dim ι
  · subst n
    have := nontrivial_of_dim_ne h
    have : IsEmpty (Exp.NegIndex ι d) :=
      ⟨fun e => (hn rfl).not_ge e.prop.le⟩
    exact L.negBasis.equivFun.injective.subsingleton
  exact L.vanish_mid h h'


end LaurentCover
end QC
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_PSpace
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projective-space line cohomology interface
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function


open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.PSpace

namespace QC

variable (A ι : Type) [CommRing A]

/-- Projective-space cohomology of twists over any ring.
`vanish`: the only possible contributions are
* degree 0 if d ≥ 0;
* top degree (#ι − 1) if d ≤ −#ι;

both requiring #ι > 0. Global sections in the first case are given by
homogeneous polynomials. In positive dimension we also get duality
by multiplication. -/
structure TwistCohom : Prop where
  finite (d i : ℤ) :
    letI := (twistModule A ι d).scalar (planeSections A ι)
    Module.Finite A ((twistModule A ι d).H i)
  vanish (d i : ℤ)
    (h₀ : 0 < Nat.card ι → i = 0 → d < 0)
    (hn : 0 < Nat.card ι → i = (Nat.card ι : ℤ) - 1 → -(Nat.card ι : ℤ) < d) :
    Subsingleton ((twistModule A ι d).H i)
  poly (hn : 0 < Nat.card ι) (d : ℕ) : Bijective (twistPoly A ι d)
  duality (hn : 1 < Nat.card ι) :
    (twistLine A ι).HasDuality (planeSections A ι) ((Nat.card ι : ℤ) - 1)
      (-(Nat.card ι : ℤ))

end QC
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Plane
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.segre_preimage_chart _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_hom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projective-space chart sections

We get the Laurent coefficient model for line bundle twists on projective
space, by
* showing that on each chart/intersection, sections are spanned by the
  expected monomials (`Plane.span_eq`), via clearing denominators and
  polynomial generation on individual charts;
* showing that on the full intersection these monomials are linearly
  independent (`Plane.independent`), by evaluation at the universal unit
  tuple over a Laurent polynomial ring.

`Plane.cover` packages this for the abstract Čech calculation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC

section
variable {R S : Type*} [CommRing R] [CommRing S]

lemma ipow_unit (u : Rˣ) (d : ℤ) : ipow (u : R) d = (↑(u ^ d) : R) := by
  cases d with
  | ofNat n => rw [Int.ofNat_eq_natCast, ipow_nat, zpow_natCast, Units.val_pow_eq_pow_val]
  | negSucc n => rw [ipow, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, Ring.inverse_unit]


lemma ipow_add {r : R} {a b : ℤ} (h : (0 ≤ a ∧ 0 ≤ b) ∨ IsUnit r) :
    ipow r (a+b) = ipow r a * ipow r b := by
  rcases h with ⟨ha,hb⟩|⟨u,rfl⟩
  · lift a to ℕ using ha; lift b to ℕ using hb
    rw [← Int.natCast_add, ipow_nat, ipow_nat, ipow_nat, pow_add]
  · rw [ipow_unit, ipow_unit, ipow_unit, zpow_add, Units.val_mul]

lemma map_ipow (f : R →+* S) (r : R) (d : ℤ) (h : 0 ≤ d ∨ IsUnit r) :
    f (ipow r d) = ipow (f r) d := by
  rcases h with h|⟨u,rfl⟩
  · lift d to ℕ using h; simp
  rw [ipow_unit]
  change (↑(Units.map f.toMonoidHom (u ^ d)) : S) = ipow (↑(Units.map f.toMonoidHom u) : S) d
  rw [ipow_unit, map_zpow]


lemma ipow_unit_mul (u : Rˣ) {r : R} {d : ℤ} (h : 0 ≤ d ∨ IsUnit r) :
    ipow (u.val * r) d = (u ^ d).val * ipow r d := by
  rcases h with h|⟨v,rfl⟩
  · lift d to ℕ using h
    simp [mul_pow]
  · rw [← Units.val_mul, ipow_unit, ipow_unit, mul_zpow, Units.val_mul]

end

lemma regAt_ipow {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
    {L : LineBundle R} {x : X} {z : R.Raw} {d : ℤ} (hz : L.RegAt x z)
    (h : 0 ≤ d ∨ IsUnit (z x)) :
    (L ^ d).RegAt x (fun y => ipow (z y) d) := by
  rcases h with h|h
  · lift d to ℕ using h
    rw [zpow_natCast]
    exact hz.pow _
  apply ((hz.unitize h).zpow d).congr
  filter_upwards [hz.eventually_isUnit h] with y hy
  rw [← ipow_unit]
  have e := map_ipow (Pi.evalRingHom (fun x => R.stalk x) y) (LineBundle.unitize z).val d
    (.inr (Units.isUnit _))
  exact e.trans (congrArg (ipow · d) (LineBundle.unitize_apply hy))


variable {ι : Type} [Fintype ι]

section
variable {R S : Type*} [CommRing R] [CommRing S]

def mon (v : ι → R) (e : ι → ℤ) := ∏ i, ipow (v i) (e i)

lemma map_mon (f : R →+* S) (v : ι → R) (e : ι → ℤ)
    (h : ∀ i, 0 ≤ e i ∨ IsUnit (v i)) :
    f (mon v e) = mon (f ∘ v) e := by
  unfold mon
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => map_ipow _ _ _ (h i)

lemma mon_add (v : ι → R) (e a : ι → ℤ) (h : ∀ i, (0 ≤ e i ∧ 0 ≤ a i) ∨ IsUnit (v i)) :
    mon v (e + a) = mon v e * mon v a := by
  unfold mon
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => ipow_add (h i)

omit [Fintype ι] in
lemma prod_zpow_sum {G : Type*} [CommGroup G] (s : Finset ι) (g : G) (e : ι → ℤ) :
    ∏ i ∈ s, g ^ e i = g ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on <;> simp [*, zpow_add]

lemma mon_scale (u : Rˣ) (v : ι → R) {d : ℤ} (e : Exp ι d)
    (h : ∀ i, 0 ≤ e i ∨ IsUnit (v i)) :
    mon (fun i => u.val * v i) e.val = (u ^ d).val * mon v e.val := by
  have hx : (u ^ d).val = ∏ i, (u ^ e i).val := by
    rw [← Units.coe_prod, prod_zpow_sum, e.sum]
  rw [hx]
  unfold mon
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => ipow_unit_mul _ (h i)


lemma mon_single [DecidableEq ι] (v : ι → R) (i : ι) (k : ℤ) :
    mon v (Pi.single i k) = ipow (v i) k := by
  unfold mon
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun j _ h => by simp [h]),
    Pi.single_eq_same]

end

open Cech CategoryTheory Limits AlgebraicGeometry
open PSpace

namespace Plane

variable (A : Type) [CommRing A]

abbrev coord (i : ι) := relX (Sp A) i
abbrev U (i : ι) := relChart (Sp A) i

def raw (e : ι → ℤ) : (space A ι).Raw := fun x => mon (fun i => coord A i x) e

variable {A} {s : Finset ι} {d : ℤ} {x : space A ι}

omit [Fintype ι] in
lemma unit (hx : x ∈ inter (U A) s) {i} (hi : i ∈ s) : IsUnit (coord A i x) :=
  (isUnit_relX ..).mpr ((mem_inter _).mp hx i hi)


variable (A)

lemma regAt_raw (e : ι → ℤ) {x : space A ι}
    (h : ∀ i, 0 ≤ e i ∨ IsUnit (coord A i x)) :
    (twistLine A ι ^ ∑ i, e i).RegAt x (raw A e) := by
  have eq : raw A e = ∏ i, (fun y => ipow (coord A i y) (e i) : (space A ι).Raw) := by
    funext y; rw [Finset.prod_apply]; rfl
  rw [← prod_zpow_sum, eq]
  exact LineBundle.regAt_prod fun i _ => regAt_ipow (reg_relX _ i x) (h i)

lemma regOn_raw {e : Exp ι d} (he : Exp.Allowed s e) :
    (twistLine A ι ^ d).RegOn (inter (U A) s) (raw A e.val) := by
  classical
  intro x hx
  have h := regAt_raw A e.val (x := x)
    (fun i => if hi : i ∈ s then .inr (unit hx hi) else .inl (he i hi))
  rwa [e.sum] at h

attribute [local instance] scalar


abbrev Section (d : ℤ) (s : Finset ι) :=
  Sec (U A) (sheaf A ι d) s

/-- Monomials allowed on a chart. -/
abbrev Idx (s : Finset ι) (d : ℤ) :=
  {e : Exp ι d // Exp.Allowed s e}

def sectionMon (e : Idx s d) : Section A d s :=
  Sheets.mkSec _ _ (Sheets.RegOn.good (regOn_raw A e.prop))

abbrev span (s : Finset ι) (d : ℤ) : Submodule A (Section A d s) :=
  Submodule.span A (Set.range (sectionMon A))

lemma mem_span (e : Idx s d) : sectionMon A e ∈ span A s d :=
  Submodule.subset_span (Set.mem_range_self e)


variable {A}

lemma raw_add (hx : x ∈ inter (U A) s)
    (e b : ι → ℤ) (he : ∀ k ∉ s, 0 ≤ e k) (hb : ∀ k ∉ s, 0 ≤ b k) :
    raw A (e + b) x = raw A e x * raw A b x :=
  mon_add _ _ _ (fun k => by
    by_cases hk : k ∈ s
    · exact .inr (unit hx hk)
    · exact .inl ⟨he k hk,hb k hk⟩)

lemma raw_inc [DecidableEq ι] (hx : x ∈ inter (U A) s) (e : Idx s d) (i : ι) :
    raw A (e.val.val + Pi.single i 1) x = raw A e.val.val x * coord A i x := by
  rw [raw_add hx _ _ e.prop (by intro k _; by_cases hk : k = i <;> simp [hk])]
  exact congrArg _ ((mon_single ..).trans (ipow_one _))

variable (A)

lemma step {i : ι} (hi : i ∈ s) (j : ι) (e : Idx s d) :
    ∃ f : Idx s d, ∀ x (hx : x ∈ inter (U A) s),
      raw A f.val.val x = raw A e.val.val x *
        (space A ι).germOs (U A i) x ((mem_inter _).mp hx i hi) (relRatio _ i j) := by
  classical
  let b : Exp ι d := ⟨e.val.val + Pi.single j 1 - Pi.single i 1, by
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, Pi.single_apply, e.val.sum]⟩

  let f : Idx s d := ⟨b, fun k hk => by
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    simpa [b, hki] using add_nonneg (e.prop k hk)
      (show 0 ≤ (Pi.single j 1 : ι → ℤ) k by by_cases h : k = j <;> simp [h])⟩
  have eq : f.val.val + Pi.single i 1 = e.val.val + Pi.single j 1 :=
    sub_add_cancel ..
  refine ⟨f,fun x hx => ?_⟩
  apply (unit hx hi).mul_left_inj.mp
  rw [← raw_inc hx f, eq, raw_inc hx e, mul_assoc, mul_comm _ (coord A i x),
    relX_mul_relRatio]


/-- Underlying stalk value. -/
abbrev val {A : Type} [CommRing A] (z : Section A d s) (x) (hx : x ∈ inter (U A) s) :
    (space A ι).Os x :=
  z x ⟨hx⟩

lemma span_chart {i : ι} (hi : i ∈ s)
    (p : MvPolynomial ι A) (e : Idx s d) :
    ∃ z ∈ span A s d, ∀ x (hx : x ∈ inter (U A) s),
      val z x hx = raw A e.val.val x *
        (space A ι).germOs (U A i) x ((mem_inter _).mp hx i hi) (chartPoly i p) := by
  induction p using MvPolynomial.induction_on generalizing e with
  | C a =>
    refine ⟨_,(span A s d).smul_mem a (mem_span A e),fun x hx => ?_⟩
    change (π A ι).spCoord a x * raw A e.val.val x = _
    rw [mul_comm]
    congr 1
    erw [Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ,
      Scheme.Hom.mapOs_germOs, chartPoly_C]
    exact ((space A ι).germOs_res (homOfLE le_top) x _ _).symm
  | add p q hp hq =>
    obtain ⟨z,hz,ez⟩ := hp e
    obtain ⟨w,hw,ew⟩ := hq e
    refine ⟨z+w,(span A s d).add_mem hz hw,fun x hx => ?_⟩
    change val z x hx + val w x hx = _
    rw [ez, ew, map_add, map_add, mul_add]

  | mul_X p j hp =>
    obtain ⟨f,hf⟩ := step A hi j e
    obtain ⟨z,hz,ez⟩ := hp f
    exact ⟨z,hz,fun x hx => by
      rw [ez,hf x hx,map_mul, chartPoly_X, map_mul, mul_assoc]
      exact congrArg _ (mul_comm _ _)⟩

attribute [local instance] separated compact

/-! Clear poles with a power of the product `X_s`. -/

section
variable [DecidableEq ι]

omit [Fintype ι] in
def marker (s : Finset ι) (n : ℕ) (j : ι) : ℤ := if j ∈ s then n else 0

lemma marker_reg (s : Finset ι) :
    (twistLine A ι ^ ∑ j, marker s 1 j).Reg (raw A (marker s 1)) :=
  fun _ => regAt_raw _ _ (fun j => .inl (by unfold marker; split <;> simp))

lemma marker_unit (s : Finset ι) :
    (space A ι).unitOpen (raw A (marker s 1)) = inter (U A) s := by
  ext x
  simp only [SetLike.mem_coe]
  rw [(marker_reg A s).mem_unitOpen, raw, mon, IsUnit.prod_iff, mem_inter]
  constructor
  · intro h i hi
    apply (isUnit_relX ..).mp
    simpa [marker, hi] using h i (Finset.mem_univ i)
  · intro h i _
    by_cases hi : i ∈ s
    · simpa [marker, hi] using (isUnit_relX ..).mpr (h i hi)
    · simp [marker, hi]


lemma marker_pow (s : Finset ι) (n : ℕ) (x) :
    raw A (marker s n) x = raw A (marker s 1) x ^ n := by
  unfold raw mon
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j ∈ s <;> simp [marker, h]

variable {A}

/-- Multiply by a monomial supported in `s` and extend as an ordinary
regular function over the single chart. -/
lemma clear {i : ι} (hi : i ∈ s)
    (z : (space A ι).Raw) (hz : (twistLine A ι ^ d).RegOn (inter (U A) s) z) :
    ∃ b : ι → ℤ, ∑ j, b j = -d ∧ (∀ j ∉ s, b j = 0) ∧
      ∃ w, (space A ι).RegOn (U A i) w ∧ ∀ x ∈ inter (U A) s, w x = raw A b x * z x := by
  rw [← marker_unit] at hz
  obtain ⟨n,f,hf,ef⟩ := ((marker_reg A s).extend_simple hz).exists
  rw [marker_unit] at ef
  let k := (∑ j, marker s 1 j) * (n : ℤ) + d
  let c : ι → ℤ := Pi.single i (-k)
  have hc : ∑ j, c j = -k := by simp [c, Pi.single_apply]
  have kc (j) (hj : j ∉ s) : c j = 0 :=
    Pi.single_eq_of_ne (by rintro rfl; contradiction) _
  refine ⟨c + marker s n, ?_, fun j hj => by simp [kc j hj, marker, hj],
    raw A c * f, ?_, ?_⟩

  · simp only [Pi.add_apply, Finset.sum_add_distrib, hc]
    have : (∑ j, marker s 1 j) * (n : ℤ) = ∑ j, marker s n j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ s <;> simp [marker,hj]
    dsimp [k]; omega
  · have hf' : (twistLine A ι ^ k).Reg f := by
      rw [show k = _ + d by rfl, zpow_add, zpow_mul, zpow_natCast]; exact hf
    intro x hx
    have h : ∀ j, 0 ≤ c j ∨ IsUnit (coord A j x) := by
      intro j
      by_cases e : j = i
      · subst j; exact .inr ((isUnit_relX ..).mpr hx)
      · simp [c,e]
    have := (regAt_raw A c h).mul (hf' x)
    rw [hc, zpow_neg, inv_mul_cancel] at this
    exact this.scheme
  · intro x hx
    rw [Pi.mul_apply, ef x hx, raw_add hx c _
      (fun j hj => (kc j hj).ge) (fun j hj => by simp [marker,hj]), marker_pow A s n, mul_assoc]

end

/-- Spanning on any intersection by allowed monomials. -/
lemma span_eq (s : Finset ι) (hs : s.Nonempty) (d : ℤ) :
    span A s d = ⊤ := by
  classical
  obtain ⟨i,hi⟩ := hs
  refine top_unique fun z _ => ?_
  obtain ⟨b,hb,kb,w,hw,ew⟩ := clear (d := d) hi z.extend z.regOn_extend
  obtain ⟨a,ha⟩ := hw.exists_section
  obtain ⟨p,rfl⟩ := chartPoly_surjective i a
  have ke (j) (hj : j ∉ s) : 0 ≤ (-b) j := by simp [kb j hj]
  let e : Idx s d := ⟨⟨-b, by simp [hb]⟩,ke⟩
  obtain ⟨t,ht,et⟩ := span_chart A hi p e
  have h : t = z := by
    ext x hx
    change val t x hx.down = _
    rw [et, ha, ew x hx.down, ← mul_assoc]
    have hmul : raw A e.val.val x * raw A b x = 1 := by
      change raw A (-b) x * _ = _
      rw [← raw_add hx.down (-b) b ke (fun j hj => (kb j hj).ge), neg_add_cancel]
      simp [raw, mon]
    rw [hmul, one_mul]
    exact z.extend_of_mem hx.down
  exact h ▸ ht


def mono (e : Exp ι d) : Full (U A) (sheaf A ι d) :=
  sectionMon A ⟨e,by simp [Exp.Allowed]⟩

variable {A} [Nonempty ι]

lemma eval_exists {B : Type} [CommRing B] (σ : A →+* B)
    (v : ι → B) (hv : ∀ i, IsUnit (v i)) (y : Sp B) :
    ∃ x ∈ inter (U A) (Finset.univ : Finset ι),
      ∃ φ : (space A ι).Os x →+* (Sp B).Os y,
      (∀ a, Sp.raw (σ a) y = φ ((π A ι).spCoord a x)) ∧
      ∃ u : ((Sp B).Os y)ˣ, ∀ i, Sp.raw (v i) y = u.val * φ (coord A i x) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨g,hg⟩ := exists_hom_unit
    (fun i y => (Sp.regAt_raw (v i) y).line) i ((hv i).map _)
  let f := prod.lift (Sp.map σ) g
  refine ⟨f y, (mem_inter _).mpr (fun j _ => ?_), f.mapOs y, fun a => ?_,
    Units.map (Pi.evalRingHom _ y).toMonoidHom hg.unit, fun j => ?_⟩

  · have e : (prod.snd : space A ι ⟶ _) (f y) = g y := by
      rw [← Scheme.Hom.comp_apply, prod.lift_snd]
    change (prod.snd : space A ι ⟶ _) (f y) ∈ PSpace.chart j
    rw [e, hg.mem_chart]
    exact (hv j).map ((Pi.evalRingHom _ y).comp Sp.raw)
  · suffices Sp.raw (σ a) = f.rawMap ((π A ι).spCoord a) from congrFun this y
    rw [← Scheme.Hom.comp_spCoord, show f ≫ π A ι = 𝟙 _ ≫ Sp.map σ by
        rw [prod.lift_fst, Category.id_comp],
      Scheme.Hom.spCoord_comp_map, Scheme.Hom.spCoord_def]
    simp
  · have : Sp.raw (v j) = hg.unit.val * f.rawMap (coord A j) := by
      rw [prod_lift_rawMap_relX, hg.unit_mul]
    exact congrFun this y


lemma relation {B : Type} [CommRing B] (σ : A →+* B)
    (v : ι → B) (hv : ∀ i, IsUnit (v i))
    (t : Finset (Exp ι d)) (a : Exp ι d → A)
    (h : ∑ e ∈ t, a e • mono A e = 0) :
    ∑ e ∈ t, σ (a e) * mon v e.val = 0 := by
  apply Sp.raw_injective
  rw [map_zero]
  funext y
  obtain ⟨x,hx,φ,hφ,u,hu⟩ := eval_exists σ v hv y
  let r := (Pi.evalRingHom _ y).comp Sp.raw
  let g : Full (U A) (sheaf A ι d) →+ (space A ι).Os x :=
    ⟨⟨fun z => z x ⟨hx⟩, rfl⟩, fun _ _ => rfl⟩
  change r _ = 0
  calc
    _ = (u ^ d).val * φ (g (∑ e ∈ t, a e • mono A e)) := ?_
    _ = 0 := by rw [h, map_zero, map_zero, mul_zero]
  rw [map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_mon _ _ _ (fun i => .inr (hv i)),
    show r ∘ v = fun i => u.val * (φ ∘ fun j => coord A j x) i from funext hu]
  have hc i := unit hx (Finset.mem_univ i)
  rw [mon_scale u (φ ∘ (fun i => coord A i x)) e (fun i => .inr ((hc i).map φ)),
    ← map_mon φ _ _ (fun i => .inr (hc i)), mul_left_comm, show r (σ (a e)) = _ from hφ (a e),
    ← map_mul]
  rfl


variable (A)
open Multiplicative

lemma independent (d : ℤ) : LinearIndependent A (mono A : Exp ι d → _) := by
  classical
  let χ := (AddMonoidAlgebra.of A (ι → ℤ)).toHomUnits
  let δ (i : ι) := ofAdd (Pi.single i 1 : ι → ℤ)
  let v (i : ι) := (χ (δ i)).val
  have hm (e : ι → ℤ) : mon v e = AddMonoidAlgebra.single e 1 := by
    change (∏ i, ipow (χ (δ i)).val (e i)) = (χ (ofAdd e)).val
    simp only [ipow_unit, ← map_zpow, ← Units.coe_prod, ← map_prod]
    have : (∏ i, δ i ^ e i) = ofAdd e := by
      apply toAdd.injective
      ext j
      simp [δ, Finset.sum_apply, Pi.single_apply]
    rw [this]
  refine linearIndependent_iff'.mpr fun t a h e he => ?_
  have hsum := relation AddMonoidAlgebra.singleZeroRingHom v
    (fun i => (χ (δ i)).isUnit) t a h
  simp only [hm] at hsum
  change (∑ e ∈ t, AddMonoidAlgebra.single 0 (a e) *
    AddMonoidAlgebra.single e.val 1) = 0 at hsum
  have := congrArg (fun z => AddMonoidAlgebra.coeff z e.val) hsum
  simpa [AddMonoidAlgebra.single_mul_single, Finsupp.single_apply, ← Exp.ext_iff, he] using this


def basis (d : ℤ) : Module.Basis (Exp ι d) A (Full (U A) (sheaf A ι d)) :=
  .mk (independent A d) (by
    rw [← span_eq A _ Finset.univ_nonempty d]
    exact Submodule.span_mono <| by rintro _ ⟨i,rfl⟩; exact ⟨i,rfl⟩)

lemma basis_apply (e : Exp ι d) : basis A d e = mono A e := by simp [basis]

def restrictL (s : Finset ι) (d : ℤ) : Section A d s →ₗ[A] Full (U A) (sheaf A ι d) :=
  ⟨restrict (U A) (sheaf A ι d) s, fun _ _ => rfl⟩

lemma restrict_injective (s : Finset ι) (hs : s.Nonempty) (d : ℤ) :
    Injective (restrictL A s d) :=
  LinearMap.injective_of_linearIndependent (span_eq A s hs d)
    ((independent A d).comp Subtype.val Subtype.val_injective)

lemma range_restrict (s : Finset ι) (hs : s.Nonempty) (d : ℤ) :
    (restrictL A s d).range =
      Submodule.span A (basis A d '' {e | Exp.Allowed s e}) := by
  rw [← Submodule.map_top, ← span_eq A s hs d, span, Submodule.map_span]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨e,rfl⟩,rfl⟩; exact ⟨e,e.prop,basis_apply A _⟩
  · rintro _ ⟨e,he,rfl⟩
    exact ⟨_,⟨⟨e,he⟩,rfl⟩,(basis_apply A e).symm⟩


omit [Nonempty ι] in
lemma affine_inter (s : Finset ι) (hs : s.Nonempty) : IsAffineOpen (inter (U A) s) := by
  have : Nonempty {i // i ∈ s} := hs.to_subtype
  rw [inter, Cube.opens_obj, Opposite.unop_op, iInf_subtype']
  exact IsAffineOpen.iInf fun _ => isAffineOpen_relChart ..

end Plane
end QC
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_PSpaceProof
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCoeFunForallAddSubgroupCarrierE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instInfSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instIsScalarTowerCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLE _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instLT _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierECx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSMulCommClassCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarCx _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instScalarQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableBot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableIInf _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableISup _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMax _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableMin _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instStableTop _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSubsingletonCarrierEQuot _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instSupSet _root_.OAI.NumberTheory.Transcendence.Cx.Subcomplex.instTop _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Twist cohomology and duality

Proof of `PSpaceCohom` by the Laurent coefficient model. We identify
the section basis with polynomial monomials; via multiplication, the
negative-exponent basis of top cohomology pairs with the section basis
of the complementary twist, by the top residue coefficient calculation
and Čech naturality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function


namespace QC
open CategoryTheory Limits AlgebraicGeometry
open Cech

variable {ι : Type} [Fintype ι]

namespace Plane

attribute [local instance] scalar

variable (A : Type) [CommRing A]

section Polynomial
open MvPolynomial

variable (ι)

def weights (d : ℕ) : Set (ι →₀ ℕ) :=
  {e | Finsupp.weight (1 : ι → ℕ) e = d}

omit [Fintype ι] in
lemma homogeneous_weights (d : ℕ) :
    homogeneousSubmodule ι A d = restrictSupport A (weights ι d) := by
  ext p
  rw [mem_restrictSupport_iff]
  change p.IsHomogeneous d ↔ _
  simp [IsHomogeneous, IsWeightedHomogeneous, Set.subset_def, weights]

lemma weights_iff (d : ℕ) (e : ι →₀ ℕ) :
    e ∈ weights ι d ↔ ∑ i, e i = d := by
  simp [weights, Finsupp.weight_apply, Finsupp.sum_fintype]


def expStd (d : ℕ) (w : weights ι d) : Exp.StdIndex ι d :=
  ⟨⟨fun i => w.val i, by exact_mod_cast (weights_iff ..).mp w.prop⟩, Exp.std (fun _ => by simp)⟩

lemma expStd_bijective (d : ℕ) : Bijective (expStd ι d) := by
  constructor
  · intro a b h
    apply Subtype.ext
    ext i
    exact Int.ofNat_inj.mp (congrArg (fun e => e.val.val i) h)
  · intro e
    let w : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (e.val i).toNat)
    have hw (i) : (w i : ℤ) = e.val i :=
      Int.toNat_of_nonneg (e.prop.nn_of (by simp) i)
    have hd : (∑ i, (w i : ℤ)) = d := by simp_rw [hw]; exact e.val.sum
    exact ⟨⟨w,(weights_iff ..).mpr (by exact_mod_cast hd)⟩,
      Subtype.ext (Exp.ext (funext hw))⟩

def polyMon (d : ℕ) (w : weights ι d) : homogeneousSubmodule ι A d :=
  ⟨monomial w.val 1, by rw [homogeneous_weights]; exact (monomial_mem_restrictSupport ..).mpr (.inl w.prop)⟩

omit [Fintype ι] in
lemma polyMon_span (d : ℕ) : Submodule.span A (Set.range (polyMon ι A d)) = ⊤ := by
  apply Submodule.map_injective_of_injective (Submodule.subtype_injective _)
  rw [Submodule.map_span, Submodule.map_top,
    Submodule.range_subtype]
  conv_rhs => rw [homogeneous_weights, restrictSupport_eq_span]
  rw [← Set.range_comp]
  congr 1
  exact Set.range_domRestrict (fun x => monomial x (1 : A)) (weights ι d)


end Polynomial

section Duality
open scoped Classical

lemma dual_basis {I J V W : Type*} [Finite J] [DecidableEq J]
    [AddCommGroup V] [AddCommGroup W] [Module A V] [Module A W]
    (b : Module.Basis I A V) (c : Module.Basis J A W) (e : I ≃ J)
    (g : V →ₗ[A] Module.Dual A W)
    (h : ∀ i j, g (b i) (c j) = if j = e i then 1 else 0) :
    Bijective g := by
  have eq : g = (b.equiv c.dualBasis e).toLinearMap :=
    b.ext fun i => c.ext fun j => by
      rw [h, LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.dualBasis_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
  rw [eq]
  exact LinearEquiv.bijective _

abbrev kdeg (ι : Type) : ℤ := -(Nat.card ι : ℤ)

variable (ι)

def minusOne : Exp.NegIndex ι (kdeg ι) :=
  ⟨⟨fun _ => -1, by simp [kdeg]⟩,fun _ => by simp⟩

variable [Nontrivial ι]

def complement (d : ℤ) : Exp.NegIndex ι d ≃ Exp.StdIndex ι (kdeg ι - d) where
  toFun i :=
    ⟨⟨fun k => -1 - i.val k, by simp [Finset.sum_sub_distrib, i.val.sum, kdeg]⟩,
      Exp.std fun k => sub_nonneg.mpr (by have := i.prop k; omega)⟩

  invFun j :=
    ⟨⟨fun k => -1 - j.val k, by simp [Finset.sum_sub_distrib, j.val.sum, kdeg]⟩,
      fun k => show -1 - j.val k < 0 by have := j.prop.nn k; omega⟩
  left_inv _ := Subtype.ext (Exp.ext (funext fun _ => sub_sub_cancel _ _))
  right_inv _ := Subtype.ext (Exp.ext (funext fun _ => sub_sub_cancel _ _))

end Duality

end Plane

lemma Cech.Good.empty {X : Type} [TopologicalSpace X] {U : ι → Opens X}
    {F : AbSh (TopSite X)} (h : Good U F) [IsEmpty ι] (n : ℤ) :
    Subsingleton (F.H n) := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have : Subsingleton ((cech U F).E n) :=
    ⟨fun _ _ => Cech.ext fun _ ⟨i,_⟩ => (IsEmpty.false i).elim⟩
  exact (h.equiv n).surjective.subsingleton

end QC
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Projective
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instCoeOutCarrierECxCarrier _root_.OAI.NumberTheory.Transcendence.CDGA.instCommRingCarrierECxOfNatInt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finiteness on projective schemes

* Projective-space bound from finite Čech.
* Resolve coherents by finite sums of a high negative power of
  the ample line.
* Downward induction with the twist calculation.
* Closed immersion pushforward.

Usage: e.g. `FiniteFor.sections (finite_projective f) hm` for finiteness
of sections. Use namespace functions rather than the dot-notation style in
the interface doc (the implicit binder in `FiniteFor` interferes).

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory Limits AlgebraicGeometry

namespace QC

lemma Cech.Good.vanish {X ι : Type} [TopologicalSpace X] [Finite ι] {U : ι → Opens X}
    {F : AbSh (TopSite X)} (h : Good U F)
    (n : ℤ) (hn : Nat.card ι ≤ n) :
    Subsingleton (F.H n) := by
  let := Fintype.ofFinite ι
  let : LinearOrder ι := WellOrderingRel.isWellOrder.linearOrder
  rw [Nat.card_eq_fintype_card] at hn
  have : Subsingleton ((cech U F).E n) := ⟨fun _ _ => ext fun s _ e => by
    have := Finset.card_le_univ s
    omega⟩
  exact (h.equiv n).surjective.subsingleton

end QC

open ModSh

namespace QC

namespace Plane


variable (A ι : Type) [CommRing A] [Finite ι]

lemma ample : (twistLine A ι).IsAmple :=
  have := QuasiCompact.compactSpace_of_compactSpace (π A ι)
  (PSpace.isVeryAmple_relO1 ι (Sp A)).isAmple

variable {A ι} {M : ModSh (space A ι).𝒪}

variable (A ι) [IsNoetherianRing A]

lemma locally_noetherian : IsLocallyNoetherian (space A ι) :=
  LocallyOfFiniteType.isLocallyNoetherian (π A ι)

end Plane

lemma descend {P : ℤ → Prop} (b : ℤ) (h : ∀ n ≥ b, P n) (s : ∀ n, P (n+1) → P n) (n : ℤ) :
    P n :=
  Int.inductionOn' n b (h b le_rfl) (fun _ _ _ => h _ (by omega))
    (fun _ _ hi => s _ (by rwa [sub_add_cancel]))


universe u

end QC
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_ModSh_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

universe u v w

variable {S : Site.{u}} {J : GrothendieckTopology S.Obj}

/-! ## Lifting binary operations -/

/-! ## Isomorphisms -/

open scoped RingSh.Realization

namespace ModSh

variable {R : RingSh S} {M N : ModSh.{_, _, v} R}

lemma isIso_iff_bijective (f : M.Hom N) :
    IsIso f.asArrow ↔ ∀ p, Function.Bijective (f p) := by
  constructor
  · intro _ p
    let g := Hom.stalk (inv f.asArrow) p
    have left : Function.LeftInverse g (f p) := fun x =>
      congrArg (fun h => Hom.stalk h p x) (IsIso.hom_inv_id f.asArrow)
    have right : Function.RightInverse g (f p) := fun x =>
      congrArg (fun h => Hom.stalk h p x) (IsIso.inv_hom_id f.asArrow)
    exact ⟨left.injective, right.surjective⟩
  · intro h
    exact (Equiv.ofBijective f h).toIso.isIso_hom

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_ModSh_TensorOperations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.hZeroOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.hZero_smul _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.AbSh.resH_id _root_.OAI.NumberTheory.Transcendence.AbSh.resH_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquivOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquiv_smul _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_H _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_inclCol _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_reindex _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.powMap_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.powMul_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sectionOfReg_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_global _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_global _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Identification of algebraic operations

On modules on a concrete site:

* Bilinear operations, multilinear operations (finite arity)
  and alternating operations are equivalently such operations
  on sections on charts.
* The tensor product represents bilinear operations on sections;
  the exterior power represents alternating operations on sections.
  So these are the ordinary tensor product and exterior power of
  module sheaves (`ModSh.tensorUniversal`, `ModSh.exteriorUniversal`).
* The tensor product is canonically the sheafification of Mathlib's
  tensor product of presheaves (`RingSh.Realization.tensorComparison`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory

universe u v

variable {X : Site.{u}}

namespace ModSh

variable {R : RingSh X}

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}

def Pairing.toSecPairing (f : M.Pairing N P) : M.SecPairing N P :=
  ⟨f.sec, fun _ _ _ => rfl⟩

lemma Pairing.bijective_toSecPairing :
    Function.Bijective (toSecPairing : M.Pairing N P → _) := by
  constructor
  · intro f g h
    ext p x y
    obtain ⟨U, i, s, t, rfl, rfl⟩ := M.sheets.exists_sec₂ N.sheets x y
    exact congrArg (fun a => a.app U s t p i) h
  · intro f
    obtain ⟨g, hg, eq⟩ := Sheets.exists_op (fun U s t => f.app U s t) (fun _ _ => f.naturality)
    refine ⟨⟨fun p => LinearMap.mk₂ (R p) (g p) ?_ ?_ ?_ ?_, hg⟩, ?_⟩
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := M.sheets.exists_sec₃ M.sheets N.sheets x y z
      change g p ((s + t) p i) _ = _
      rw [eq, eq, eq, map_add]
      rfl
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ M.sheets N.sheets x y z
      change g p ((s • t) p i) _ = _
      rw [eq, eq, map_smul]
      rfl
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := M.sheets.exists_sec₃ N.sheets N.sheets x y z
      change g p _ ((t + u) p i) = _
      rw [eq, eq, eq, map_add]
      rfl
    · intro x y z
      obtain ⟨U, i, s, t, u, rfl, rfl, rfl⟩ := R.sheets.exists_sec₃ M.sheets N.sheets x y z
      change g p _ ((s • u) p i) = _
      rw [eq, eq, map_smul]
      rfl
    · ext; exact eq ..

variable (M N P)

/-- Tensor product represents bilinear operations on sections. -/
def tensorUniversal : (M.tensor N).Hom P ≃ M.SecPairing N P :=
  _root_.Equiv.trans ⟨Hom.curry, Pairing.lift, Hom.lift_curry, Pairing.curry_lift⟩
    (_root_.Equiv.ofBijective _ Pairing.bijective_toSecPairing)

variable {M N P}

variable {ι : Type*}

variable [Finite ι]

section

variable {M : ι → ModSh R}

lemma Multi.bijective_toSecMulti :
    Function.Bijective (toSecMulti : Multi M N → _) := by
  constructor
  · intro f g h
    ext p x
    obtain ⟨U, i, s, rfl⟩ := exists_sec_pi x
    exact congrArg (fun a => a.app U s p i) h
  · intro f
    let g (p : X.pt) : (∀ j, M j p) → N p := Sheets.secLift (a := (pi M).sheets)
      (fun U i s => f.app U (piSec M U s) p i)
      (fun U V a i s => congrArg (fun t : N.Sec V => t p i) (f.naturality a (piSec M U s)))
    have e (U : X.Obj) (s : (pi M).Sec U) p i :
        g p (s p i) = f.app U (piSec M U s) p i := Sheets.secLift_app _ _ i s
    have e' (U : X.Obj) (s : ∀ j, (M j).Sec U) p i :
        g p (fun j => s j p i) = f.app U s p i :=
      e U ((piSec M U).symm s) p i
    have hg : (pi M).sheets.Map N.sheets g :=
      fun U s hs =>
        let t := (pi M).sheets.mkSec s hs
        (f.app U (piSec M U t)).good.congr fun p i => (e U t p i).symm
    let g' (p : X.pt) : MultilinearMap (R p) (fun j => M j p) (N p) := {
      toFun := g p
      map_update_add' x j y z := by
        obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := (pi M).sheets.exists_sec₃
          (M j).sheets (M j).sheets x y z
        have he : s p i = fun k => piSec M U s k p i := rfl
        change g p (Function.update _ j ((t+v) p i)) = _
        rw [he, eval_update, eval_update, eval_update, e', e', e', MultilinearMap.map_update_add]
        rfl
      map_update_smul' x j y z := by
        obtain ⟨U, i, s, t, v, rfl, rfl, rfl⟩ := (pi M).sheets.exists_sec₃ R.sheets (M j).sheets x y z
        have he : s p i = fun k => piSec M U s k p i := rfl
        change g p (Function.update _ j ((t • v) p i)) = _
        rw [he, eval_update, eval_update, e', e', MultilinearMap.map_update_smul]
        rfl }
    exact ⟨⟨g', hg⟩, by ext; exact e' ..⟩

end

lemma Alt.bijective_toSecAlt :
    Function.Bijective (toSecAlt : Alt M N ι → _) := by
  classical
  constructor
  · intro f g h
    ext p x
    obtain ⟨U, i, s, rfl⟩ := exists_sec_pi (M := fun _ => M) x
    exact congrArg (fun a => a.app U s p i) h
  · intro f
    obtain ⟨g, hg⟩ := (Multi.bijective_toSecMulti (M := fun _ : ι => M) (N := N)).surjective
      ⟨fun U => (f.app U).toMultilinearMap, f.naturality⟩
    have e (U : X.Obj) (s : ι → M.Sec U) p i :
        g p (fun j => s j p i) = f.app U s p i :=
      congrArg (fun a => a.app U s p i) hg
    let g' (p : X.pt) : M p [⋀^ι]→ₗ[R p] N p := {
      toMultilinearMap := g p
      map_eq_zero_of_eq' x j k h ne := by
        obtain ⟨U, i, s, rfl⟩ := exists_sec_pi (M := fun _ => M) x
        let t := Function.update s j (s k)
        have ht : (fun a => t a p i) = (fun a => s a p i) := by
          funext a
          dsimp only [t]
          by_cases a = j
          · subst a; rw [Function.update_self]; exact h.symm
          · rw [Function.update_of_ne ‹_›]
        change g p _ = _
        rw [← ht, e, AlternatingMap.map_eq_zero_of_eq _ t (by simp [t, ne.symm]) ne]
        rfl }
    exact ⟨⟨g', g.good⟩, by ext; exact e ..⟩

variable (M N)

/-- Exterior power represents alternating operations on sections. -/
def exteriorUniversal (n : ℕ) : (M.exterior n).Hom N ≃ SecAlt M N (Fin n) :=
  _root_.Equiv.trans ⟨(M.wedgeSh n).postcomp, Alt.lift, Alt.lift_postcomp, Alt.postcomp_lift⟩
    (_root_.Equiv.ofBijective _ Alt.bijective_toSecAlt)

end ModSh

namespace RingSh.Realization

open Opposite MonoidalCategory

/-! ## Tensor comparison -/

section MathlibTensor

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
variable (M N : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))

def presheafTMul (U : Cᵒᵖ) :
    M.obj U →ₗ[(R ⋙ forget₂ _ RingCat).obj U]
    N.obj U →ₗ[(R ⋙ forget₂ _ RingCat).obj U] (M ⊗ N).obj U :=
  TensorProduct.mk _ _ _

lemma presheafTMul_naturality {U V : Cᵒᵖ} (i : U ⟶ V) (m : M.obj U) (n : N.obj U) :
    (M ⊗ N).restrictₛₗ i (presheafTMul M N U m n) =
      presheafTMul M N V (M.restrictₛₗ i m) (N.restrictₛₗ i n) :=
  PresheafOfModules.Monoidal.tensorObj_map_tmul i m n

variable {M N} {M' N' P : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)}

lemma presheafTMul_ext {f g : M ⊗ N ⟶ P}
    (h : ∀ U m n, f.app U (presheafTMul M N U m n) = g.app U (presheafTMul M N U m n)) :
    f = g :=
  PresheafOfModules.hom_ext fun U => ModuleCat.MonoidalCategory.tensor_ext (h U)

lemma exists_tensor_app
    (φ : ∀ U, M.obj U →ₗ[(R ⋙ forget₂ _ RingCat).obj U]
      N.obj U →ₗ[(R ⋙ forget₂ _ RingCat).obj U] P.obj U)
    (h : ∀ ⦃U V⦄ (i : U ⟶ V) m n,
      φ V (M.restrictₛₗ i m) (N.restrictₛₗ i n) = P.restrictₛₗ i (φ U m n)) :
    ∃ f : M ⊗ N ⟶ P, ∀ U m n, f.app U (presheafTMul M N U m n) = φ U m n := by
  let g (U) : (M ⊗ N).obj U ⟶ P.obj U := ModuleCat.ofHom (TensorProduct.lift (φ U))
  have e U m n : g U (presheafTMul M N U m n) = φ U m n := TensorProduct.lift.tmul m n
  refine ⟨{ app := g, naturality := ?_ }, e⟩
  intro U V i
  refine ModuleCat.MonoidalCategory.tensor_ext (fun m n => ?_)
  change g V ((M ⊗ N).restrictₛₗ i (presheafTMul M N U m n)) =
    P.restrictₛₗ i (g U (presheafTMul M N U m n))
  rw [presheafTMul_naturality, e, e, h]

end MathlibTensor

variable {J : GrothendieckTopology X.Obj}
variable {R : RingSh.{u, v} X} {R' : Sheaf J CommRingCat.{max u v}}

abbrev asRingSheaf (R' : Sheaf J CommRingCat.{max u v}) : Sheaf J RingCat :=
  (sheafCompose _ (forget₂ _ RingCat)).obj R'

variable (e : Realization R (asRingSheaf R')) (M N : ModSh.{u, v, max u v} R)

abbrev presheafModFunctor :
    ModSh.{u, v, max u v} R ⥤ PresheafOfModules (R'.obj ⋙ forget₂ _ RingCat) :=
  e.modFunctor ⋙ SheafOfModules.forget _

abbrev presheafTensor := e.presheafModFunctor.obj M ⊗ e.presheafModFunctor.obj N

def secTMul (U : X.Obj) :
    M.Sec U → N.Sec U → (e.presheafTensor M N).obj (op U) :=
  fun s t => presheafTMul _ _ (op U) s t

variable {M N} {P : ModSh.{u, v, max u v} R}

def secPairing (f : e.presheafTensor M N ⟶ e.presheafModFunctor.obj P) :
    M.SecPairing N P where
  app U := by
    let g := LinearMap.compr₂
      (presheafTMul (e.presheafModFunctor.obj M) (e.presheafModFunctor.obj N) (op U))
      (f.app (op U)).hom
    exact LinearMap.mk₂ _ (fun x y => g x y)
      (fun x y z => g.map_add₂ x y z)
      (fun r x y => by
        obtain ⟨r, rfl⟩ := (e.app U).surjective r
        exact g.map_smul₂ r x y)
      (fun x y z => (g x).map_add y z)
      (fun r x y => by
        obtain ⟨r, rfl⟩ := (e.app U).surjective r
        exact (g x).map_smul r y)
  naturality {U V} i s t := by
    have eq := PresheafOfModules.naturality_apply f i.op (e.secTMul M N U s t)
    exact (congrArg (f.app (op V))
      (presheafTMul_naturality (e.presheafModFunctor.obj M) (e.presheafModFunctor.obj N) i.op s t).symm).trans eq

lemma bijective_secPairing :
    Function.Bijective (e.secPairing (M := M) (N := N) (P := P)) := by
  constructor
  · intro f g h
    exact presheafTMul_ext fun U m n => congrArg (fun a => a.app U.unop m n) h
  · intro g
    obtain ⟨f, h⟩ := exists_tensor_app
      (M := e.presheafModFunctor.obj M)
      (N := e.presheafModFunctor.obj N)
      (P := e.presheafModFunctor.obj P)
      (fun U => LinearMap.mk₂ _ (fun m n => g.app U.unop m n)
        (fun x y z => (g.app U.unop).map_add₂ x y z)
        (fun r x y => (g.app U.unop).map_smul₂ (e.app _ r) x y)
        (fun x y z => (g.app U.unop x).map_add y z)
        (fun r x y => (g.app U.unop x).map_smul (e.app _ r) y))
      (fun _ _ i m n => g.naturality i.unop m n)
    exact ⟨f, ModSh.SecPairing.ext (funext fun U =>
      LinearMap.ext fun s => LinearMap.ext fun t => h (op U) s t)⟩

variable (M N)

def tensorArrow : e.presheafTensor M N ⟶ e.presheafModFunctor.obj (M.tensor N) :=
  (e.bijective_secPairing.surjective (M.tmul N).toSecPairing).choose

lemma tensorArrow_tmul (U : X.Obj) (s : M.Sec U) (t : N.Sec U) :
    (e.tensorArrow M N).app (op U) (e.secTMul M N U s t) =
      ((M.tmul N).sec U s t : (M.tensor N).Sec U) :=
  congrArg (fun a => a.app U s t)
    (e.bijective_secPairing.surjective (M.tmul N).toSecPairing).choose_spec

lemma bijective_comp_tensorArrow :
    Function.Bijective (fun f : (M.tensor N).Hom P =>
      e.tensorArrow M N ≫ e.presheafModFunctor.map f) := by
  have h (f : (M.tensor N).Hom P) :
      e.secPairing (e.tensorArrow M N ≫ e.presheafModFunctor.map f) =
      M.tensorUniversal N P f := by
    refine ModSh.SecPairing.ext (funext fun U =>
      LinearMap.ext fun s => LinearMap.ext fun t => ?_)
    exact congrArg (f.sec U) (e.tensorArrow_tmul M N U s t)
  rw [← Function.Bijective.of_comp_iff' e.bijective_secPairing]
  change Function.Bijective (fun f : (M.tensor N).Hom P =>
    e.secPairing (e.tensorArrow M N ≫ e.presheafModFunctor.map f))
  simp_rw [h]
  exact (M.tensorUniversal N P).bijective

variable {M N} {M' N' : ModSh.{u, v, max u v} R}

variable (M N)

lemma isIso_adj_equivalence {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : E ⥤ D) [F.IsEquivalence] {L : C ⥤ D} {G : D ⥤ C} (a : L ⊣ G)
    {c : C} {m : E} (f : c ⟶ G.obj (F.obj m))
    (h : ∀ n, Function.Bijective (fun g : m ⟶ n => f ≫ G.map (F.map g))) :
    IsIso ((a.homEquiv _ _).symm f) := by
  let x := (a.homEquiv _ _).symm f
  have he (n : E) : Function.Bijective (fun g : F.obj m ⟶ F.obj n => x ≫ g) := by
    apply (Function.Bijective.of_comp_iff _ (show Function.Bijective
      (F.map : (m ⟶ n) → _) from ⟨F.map_injective, F.map_surjective⟩)).mp
    apply ((a.homEquiv c (F.obj n)).bijective.of_comp_iff' _).mp
    simpa only [Function.comp_def, x, a.homEquiv_naturality_right,
      _root_.Equiv.apply_symm_apply] using h n
  obtain ⟨n, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage F (L.obj c)
  obtain ⟨g, hg⟩ := (he n).surjective j.inv
  dsimp only at hg
  change IsIso x
  have hx : x ≫ g ≫ j.hom = 𝟙 _ := by rw [← Category.assoc, hg];simp
  exact ⟨g ≫ j.hom, hx, (he m).injective (by simp [← Category.assoc, hg])⟩

section

open scoped ToposInterop

def modSheafify (R' : Sheaf J CommRingCat.{max u v}) :
    PresheafOfModules.{max u v} (R'.obj ⋙ forget₂ _ RingCat) ⥤
      SheafOfModules (asRingSheaf R') :=
  PresheafOfModules.sheafification (R₀ := (asRingSheaf R').obj) (𝟙 (asRingSheaf R').obj)

def sheafifyAdj (S : Sheaf J RingCat.{max u v}) :
    PresheafOfModules.sheafification.{max u v} (𝟙 S.obj) ⊣ SheafOfModules.forget S :=
  PresheafOfModules.sheafificationAdjunction.{max u v} (𝟙 S.obj)

def modSheafifyAdj (R' : Sheaf J CommRingCat.{max u v}) :
    modSheafify R' ⊣ (SheafOfModules.forget (asRingSheaf R') :
      _ ⥤ PresheafOfModules.{max u v} (R'.obj ⋙ forget₂ _ RingCat)) :=
  sheafifyAdj _

end

variable {L : PresheafOfModules.{max u v} (R'.obj ⋙ forget₂ _ RingCat) ⥤
    SheafOfModules (asRingSheaf R')}
  (a : L ⊣ SheafOfModules.forget (asRingSheaf R'))

def tensorCompare :
    L.obj (e.presheafTensor M N) ⟶
    e.modFunctor.obj (M.tensor N) :=
  (a.homEquiv _ _).symm (e.tensorArrow M N)

instance instIsIsoSheafOfModulesObjAsRingSheafTensorCompare : IsIso (e.tensorCompare M N a) :=
  isIso_adj_equivalence e.modFunctor a (m := M.tensor N) (e.tensorArrow M N)
    (fun _ => e.bijective_comp_tensorArrow M N)

/-- Comparison with the sheafification of the Mathlib presheaf tensor product.
Use e.g. `modSheafifyAdj` as adjunction, the one in Mathlib for identity change
of rings. `tensorCompare_adj` and `tensorArrow_tmul` say that pure tensors on the
presheaf side go to pure tensors on the concrete side.
-/
def tensorComparison :
    L.obj (e.presheafTensor M N) ≅
    e.modFunctor.obj (M.tensor N) :=
  asIso (e.tensorCompare M N a)

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_ToposInterop_ChartMaps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chart maps

If a geometric map is presented by a functor on charts, this
functor is continuous. Identify the induced direct image (by
evaluation on charts) and inverse image (mate).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace ToposInterop

variable {C₁ C₂ D₁ D₂ : Type*}
variable [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
variable {L₁ : C₁ ⥤ D₁} {R₁ : D₁ ⥤ C₁}
variable {L₂ : C₂ ⥤ D₂} {R₂ : D₂ ⥤ C₂}
variable (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂)
variable {F : C₁ ⥤ C₂} {G : D₁ ⥤ D₂}
variable (e : R₁ ⋙ F ≅ G ⋙ R₂)

lemma leftAdjointMap_adj {X : C₁} {Y : D₁} (f : L₁.obj X ⟶ Y) :
    (b.homEquiv (F.obj X) (G.obj Y)) ((leftAdjointMap a b e).app X ≫ G.map f) =
      F.map ((a.homEquiv X Y) f) ≫ e.hom.app Y := by
  rw [b.homEquiv_unit, a.homEquiv_unit, F.map_comp, R₂.map_comp,
    Category.assoc, show F.map (R₁.map f) ≫ e.hom.app Y =
      e.hom.app _ ≫ R₂.map (G.map f) from e.hom.naturality f,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (fun t => t ≫ R₂.map (G.map f)) (unit_mateEquiv_symm a b e.hom X).symm

variable [F.Full] [F.Faithful] [G.IsEquivalence]

instance instIsIsoFunctorLeftAdjointMap : IsIso (leftAdjointMap a b e) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have H (Y : D₁) : Function.Bijective
      (fun f : G.obj (L₁.obj X) ⟶ G.obj Y => (leftAdjointMap a b e).app X ≫ f) := by
    have hf : Function.Bijective (F.map : (X ⟶ R₁.obj Y) → _) :=
      ⟨F.map_injective,F.map_surjective⟩
    have hg : Function.Bijective (G.map : (L₁.obj X ⟶ Y) → _) :=
      ⟨G.map_injective,G.map_surjective⟩
    rw [← hg.of_comp_iff, ← (b.homEquiv (F.obj X) (G.obj Y)).bijective.of_comp_iff']
    simp only [Function.comp_def, leftAdjointMap_adj]
    exact (e.app Y).homToEquiv.bijective.comp (hf.comp (a.homEquiv X Y).bijective)
  rw [isIso_iff_coyoneda_map_bijective]
  intro Y
  let i := G.objObjPreimageIso Y
  rw [← i.homToEquiv.bijective.of_comp_iff]
  change Function.Bijective (fun f => (leftAdjointMap a b e).app X ≫ f ≫ i.hom)
  simp only [← Category.assoc]
  exact i.homToEquiv.bijective.comp (H _)

def leftAdjointComparison : F ⋙ L₂ ≅ L₁ ⋙ G :=
  asIso (leftAdjointMap a b e)

end ToposInterop

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_RingSh_DirectImage
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing ringed geometric morphisms and direct/inverse images

For `f : Geom X Y` with `φ : RingSh.Map f S R` (a morphism of ringed
(pointed) topoi) we have an adjunction between modules.
The `RingSh.Map` datum is equivalently the usual morphism into the
direct image ring.

If `f` is presented by a functor on chart categories (`Geom.Models`),
we have a corresponding morphism of Mathlib sheaves of rings
(`RingSh.Realization.Compatible`, `mapHom`; bijective correspondence
in a stable universe range). We identify pushforward and pullback of
modules with Mathlib's, compatibly with adjunction (`pushIso`, `pullIso`).
In particular:

* For a `ModSh.Map`, we have `pushArrow` the corresponding Mathlib
  module morphism to the pushforward; it is defined by the formula
  on sections one expects from the given stalk maps.
  This correspondence is bijective.
* We also have `pullArrow`, the adjoint Mathlib morphism.
* `IsPush` iff `pushArrow` an iso; `IsBC` iff `pullArrow` an iso.

The comparison results have natural stable universe constraints; when
working across several site/coefficients universes, the precise levels
may need to be given explicitly. `pullIso` etc take a right-adjointness
instance as required by the statement (Mathlib's pullback construction);
this is available by `Compatible.isRightAdjoint`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite
open scoped RingSh.Realization

universe x y z a b v w

variable {X : Site.{x}} {Y : Site.{y}} {f : Geom X Y}
variable {R : RingSh.{x, a} X} {S : RingSh.{y, b} Y}

variable {J : GrothendieckTopology X.Obj} {K : GrothendieckTopology Y.Obj}
variable {R' : Sheaf J RingCat.{z}} {S' : Sheaf K RingCat.{z}}
variable {F : Y.Obj ⥤ X.Obj} [F.IsContinuous K J]

namespace RingSh.Realization

variable (e : Realization R R') (d : Realization S S') (m : f.Models F)
variable (φ : RingSh.Map f S R)

variable (φ' : S' ⟶ (F.sheafPushforwardContinuous RingCat K J).obj R')

/-! ## Pushforward and pullback of modules -/

variable {e d m φ φ'}

namespace Compatible

variable (h : Compatible e d m φ φ')
variable {N : ModSh.{y, b, max x y w} S} {M : ModSh.{x, a, max x y w} R}

def pushIsoApp (M : ModSh.{x, a, max x y w} R) :
    d.modFunctor.obj (φ.pushMod M) ≅
      (SheafOfModules.pushforward φ').obj (e.modFunctor.obj M) :=
  let v := pushArrow.{x, y, z, a, b, w} h (φ.counitMod M)
  have : IsIso v := (isIso_iff_bijective v).mpr (fun U => m.bijective_eval (a := M.sheets) U)
  asIso v

/-- Pushforward comparison. -/
def pushIso :
    (φ.pushFunctor : ModSh.{x, a, max x y w} R ⥤ _) ⋙ d.modFunctor ≅
      e.modFunctor ⋙ SheafOfModules.pushforward φ' :=
  NatIso.ofComponents (pushIsoApp.{x, y, z, a, b, w} h) (by
    intro M M' v
    ext U s
    exact Sheets.Hom.ext <| funext fun p => funext fun i =>
      φ.counitMod_pushHom v p ((show (φ.pushMod M).Sec U.unop from s)
        (f p) (m.sec _ p i)))

lemma pushArrow_eq (u : ModSh.Map φ N M) :
    pushArrow.{x, y, z, a, b, w} h u =
      d.modFunctor.map u.transpose ≫ (pushIsoApp.{x, y, z, a, b, w} h M).hom := by
  ext U s
  exact Sheets.Hom.ext <| funext fun p => funext fun i =>
    (u.counitMod_transpose p ((show N.Sec U.unop from s) (f p) (m.sec _ p i))).symm

variable [(SheafOfModules.pushforward.{max x y a w} φ').IsRightAdjoint]
variable {N : ModSh.{y, b, max x y a w} S} {M : ModSh.{x, a, max x y a w} R}

/-- Pullback comparison (the mate of pushforward comparison). -/
def pullIso :
    (d.modFunctor : ModSh.{y, b, max x y a w} S ⥤ _) ⋙ SheafOfModules.pullback φ' ≅
      φ.pullFunctor ⋙ e.modFunctor :=
  have : (e.modFunctor : ModSh.{x, a, max x y a w} R ⥤ _).IsEquivalence :=
    (modEquivalence.{x, max y a w} e).isEquivalence_functor
  ToposInterop.leftAdjointComparison (Map.modAdjunction.{x, y, a, b, w} φ)
    (SheafOfModules.pullbackPushforwardAdjunction φ')
    (pushIso.{x, y, z, a, b, max a w} h)

def pullIsoApp (N : ModSh.{y, b, max x y a w} S) :
    (SheafOfModules.pullback φ').obj (d.modFunctor.obj N) ≅ e.modFunctor.obj (φ.pullMod N) :=
  (pullIso.{x, y, z, a, b, w} h).app N

lemma pullArrow_eq (u : ModSh.Map φ N M) :
    pullArrow.{x, y, z, a, b, w} h u =
      (pullIsoApp.{x, y, z, a, b, w} h N).hom ≫ e.modFunctor.map u.fromPull := by
  apply ((SheafOfModules.pullbackPushforwardAdjunction φ').homEquiv _ _).injective
  rw [pullArrow, _root_.Equiv.apply_symm_apply]
  have eq := ToposInterop.leftAdjointMap_adj (Map.modAdjunction.{x, y, a, b, w} φ)
    (SheafOfModules.pullbackPushforwardAdjunction φ')
    (pushIso.{x, y, z, a, b, max a w} h)
    (X := N) (Y := M) u.fromPull
  have eh : ((Map.modAdjunction.{x, y, a, b, w} φ).homEquiv N M) u.fromPull = u.transpose := by
    rw [Map.modAdjunction_homEquiv.{x, y, a, b, w}]
    exact φ.pullPushHom_fromPull u
  rw [eh] at eq
  rw [pushArrow_eq.{x, y, z, a, b, max a w}]
  exact eq.symm

lemma isIso_pullArrow (u : ModSh.Map φ N M) :
    IsIso (pullArrow.{x, y, z, a, b, w} h u) ↔ u.IsBC := by
  rw [pullArrow_eq.{x, y, z, a, b, w}, isIso_comp_left_iff, isIso_iff_of_reflects_iso,
      u.isBC_iff_bijective_fromPull]
  exact ModSh.isIso_iff_bijective _

end Compatible

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_RingSh_SchemeModules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

variable {X Y Z : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.ModSh.Map

open Scheme.Modules

attribute [local instance] instIsRightAdjointSheafOfModulesOpensCarrierCarrierCommRingCatRingCatSheafPushforwardToRingCatSheafHom_solutions
variable {f : X ⟶ Y} {g : Y ⟶ Z}
  {M M' : ModSh.{0, 0, 0} X.𝒪} {N N' : ModSh.{0, 0, 0} Y.𝒪} {P : ModSh.{0, 0, 0} Z.𝒪}
  (u : Map f.map𝒪 N M) (v : Map g.map𝒪 P N)

lemma isIso_schemePullArrow : IsIso u.schemePullArrow ↔ u.IsBC :=
  f.map𝒪_compatible.isIso_pullArrow u

end OAI.NumberTheory.Transcendence.ModSh.Map
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_QC_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite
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

lemma freeOn_iso_iff :
    M.FreeOn U I ↔ Nonempty (((R.free I).onSet U) ≅ M.onSet U) := by
  constructor
  · rintro ⟨g, hg, s⟩
    exact ⟨(ModSh.Equiv.ofBijective hg.onSet (fun x => s _ x.2)).toIso⟩
  · rintro ⟨g⟩
    obtain ⟨f, hf, a⟩ := ModSh.Hom.exists_extend g.hom U.isOpen
    refine ⟨f, hf, fun x hx => (funext (a ⟨x, hx⟩)).symm ▸ ?_⟩
    exact (ModSh.isIso_iff_bijective g.hom).mp g.isIso_hom ⟨x, hx⟩

end QC.Bridge
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_InvertibleSheaves
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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

/-- Realization in mathlib sheaves of modules. -/
def realize (L : X.Line) : X.Modules := X.modFunctor.obj L.toMod

lemma isomorphic_iff {L M : X.Line} : L.Isomorphic M ↔ Nonempty (realize L ≅ realize M) := by
  rw [LineBundle.isomorphic_iff_equiv]
  constructor
  · rintro ⟨e⟩
    exact ⟨X.modFunctor.mapIso e.toIso⟩
  · rintro ⟨e⟩
    let i : L.toMod ≅ M.toMod := X.modEquivalence.fullyFaithfulFunctor.preimageIso e
    exact ⟨ModSh.Equiv.ofBijective i.hom ((ModSh.isIso_iff_bijective _).mp i.isIso_hom)⟩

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

theorem realize_mul (L M : X.Line) :
    Nonempty (realize (L*M) ≅ X.modFunctor.obj (L.toMod.tensor M.toMod)) :=
  ⟨X.modFunctor.mapIso (M.toMod.tensorTwist L).toIso.symm⟩

variable (L : X.Line)

/-- The raw regular sections are exactly global sections. -/
def sections : Γ(realize L, ⊤) ≃ {s : X.Raw // L.Reg s} :=
  (X.modSec L.toMod _).toEquiv.trans
    { toFun := fun t => ⟨fun x => t x ⟨trivial⟩, fun x => by
        have : L.toMod.sheets.RegOn (⊤ : X.Opens) (fun x => t x ⟨trivial⟩) :=
          Sheets.regOn_iff_good.mpr t.good
        exact this (x := x) trivial⟩
      invFun := fun s => L.toMod.sheets.mkSec (fun x _ => s.1 x)
        (Sheets.regOn_iff_good.mp (fun x _ => s.2 x))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end OAI.NumberTheory.Vojta.Geometry.Line
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Comparison_TensorProduct
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.hZeroOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.hZero_smul _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.AbSh.resH_id _root_.OAI.NumberTheory.Transcendence.AbSh.resH_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquivOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquiv_smul _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_H _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_app _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_inclCol _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_reindex _root_.OAI.NumberTheory.Transcendence.CxSh.resOpen_refl _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.LineBundle.powMap_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.powMul_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.sectionOfReg_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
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
-- module Solutions.OAIQ843VT.Vojta_Comparison_LineBundle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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

/-! ### Line of a divisor -/

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_Archimedean
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hermitian metrics in stalk coordinates -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (heightCertificate HermitianMetric)
open Geometry.Bridge (sheaf)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ sp k} {L : X.Line} {M : X.Modules}

lemma continuous_test {X : Scheme.{0}} (L : X.Line) (c : X.pt ℂ → ℝ) :
  (∀ {x : X.pt ℂ} {s : X.Raw}, L.RegAt x.support s → IsUnit (s x.support) →
    ContinuousAt (fun y => c y * ‖y.eval s‖) x) ↔
  ∀ (U : X.Opens) (s : X.Raw), L.RegOn U s → (∀ x ∈ U, IsUnit (s x)) →
    ContinuousOn (fun y => c y * ‖y.eval s‖) {y | y.support ∈ U} := by
  constructor
  · exact fun h _ _ hr hu _ hx => (h (hr hx) (hu _ hx)).continuousWithinAt
  · intro h x s hr hu
    obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp
      (hr.eventually.and (hr.eventually_isUnit hu))
    exact (h ⟨U, ho⟩ s (fun _ hy => (hU hy).1) (fun _ hy => (hU hy).2)).continuousAt
      ((ho.preimage Scheme.pt.continuous_support).mem_nhds hx)

local instance instTopologicalSpaceRingHomComplex_q843 (R : Type) [CommRing R] : TopologicalSpace (R →+* ℂ) :=
  .induced (fun p => (p : R → ℂ)) inferInstance

/-- Metric on a framed line bundle associated to the given Hermitian scale. -/
def metric [NumberField k] (e : M ≅ sheaf L) (H : Hermitian π (coord e)) :
    HermitianMetric L where
  scale x := H.scale x.hom
  pos _ := H.pos _
  conj _ := H.conj _
  continuous := (continuous_test ..).mpr (by
    intro U r reg gen
    obtain ⟨s, hs⟩ := lift_section e reg
    have frame (x : X) (hx : x ∈ U) : Generates M s x hx := by
      rw [raw_generates e, hs x hx]
      exact gen x hx
    refine chart_test π _ _ fun R _ i _ hi σ => ?_
    refine (H.continuous U s frame R i hi σ).congr fun p _ => ?_
    let x := i.pt (Sp.pt p)
    have hx : x.support ∈ U := hi _
    change H.scale x.hom * ‖x.eval r‖ = H.scale x.hom * ‖value _ _ x.hom _‖
    erw [value_eq, x.eval_congr (hs _ hx)])

attribute [local instance] OAI.NumberTheory.Vojta.Comparison.instTopologicalSpaceRingHomComplex_solutions
/-- The Hermitian scale in the stalk coordinates of the chosen presentation. -/
def hermitian (π : X ⟶ sp k) (e : M ≅ sheaf L) (H : HermitianMetric L) :
    Hermitian π (coord e) where
  scale x := H.scale ⟨x⟩
  pos _ := H.pos _
  conj _ := H.conj _
  continuous U s frame R _ i _ hi σ := by
    have hc := (continuous_test L H.scale).mp H.continuous U _ (raw_regOn e s)
      (fun x hx => (raw_generates ..).mp (frame x hx))
    refine (hc.comp (i.continuous_pt.comp chart_in).continuousOn
      (fun p _ => hi _)).congr fun p _ => ?_
    let x := i.pt (Sp.pt p)
    change H.scale x * ‖value _ _ x.hom _‖ = H.scale x * ‖x.eval (raw e s)‖
    erw [value_eq]

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_LocalOrder
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local orders in stalk coordinates

The generic-fibre identification for a model determines a scalar for every
choice of stalk coordinates. Its value at a frame compares the two orders,
and generates the model lattice over the completed valuation ring.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (heightCertificate cvHeights lineMeaning LineModel)
open Geometry.Bridge (sheaf)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ sp k} {L : X.Line} {M : X.Modules}

/-- Represent the line bundles and the generic-fibre isomorphism. -/
structure Chart (m : Model π M) (e : M ≅ sheaf L) where
  extension : m.Y.Line
  present : m.ext ≅ sheaf extension
  unit : X.Rawˣ
  regular : (L / m.j.lineMap extension).Reg unit.val
  restrict {U : m.Y.Opens} (s : Γ(m.ext, U)) (x : X) (hx : m.j x ∈ U) :
    raw e (restrictSection m s) x = unit.val x * m.j.rawMap (raw present s) x

variable {m : Model π M} {e : M ≅ sheaf L}
variable {F : Type} [Field F]

abbrev Chart.rep (c : Chart m e) : LineModel π L :=
  ⟨_, _, m.proper, _, m.genericFibre, c.extension, c.unit, c.regular⟩

open OAI.NumberTheory.Transcendence.LineBundle

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_BundleProperties
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry
namespace BoundaryProperties

variable {X : Scheme.{0}} {n : ℕ}

namespace Alt

variable {A P N N' : X.Modules}

def post (a : Alt A P n) (h : P ⟶ N) : Alt A N n where
  app U :=
    let l : Γ(P, U) →ₗ[Γ(X, U)] Γ(N, U) :=
      { (h.app U).hom with map_smul' := h.app_smul }
    l.compAlternatingMap (a.app U)
  natural {U V} i v :=
    (ConcreteCategory.congr_hom (h.mapPresheaf.naturality i.op).symm (a.app U v)).trans
      (congrArg (fun t => h.app V t) (a.natural i v))

lemma post_comp (a : Alt A P n) (h : P ⟶ N) (h' : N ⟶ N') :
    (a.post h).post h' = a.post (h ≫ h') := by
  ext; rfl

lemma post_id (a : Alt A P n) : a.post (𝟙 _) = a := by
  ext; rfl

def congrPost (j : N ≅ N') : Alt A N n ≃ Alt A N' n where
  toFun a := a.post j.hom
  invFun a := a.post j.inv
  left_inv a := by dsimp; rw [post_comp, j.hom_inv_id, post_id]
  right_inv a := by dsimp; rw [post_comp, j.inv_hom_id, post_id]

end Alt

variable {M N : ModSh.{0, 0, 0} X.𝒪}

abbrev F (M : ModSh.{0, 0, 0} X.𝒪) := X.modFunctor.obj M

def ofSecAlt (a : M.SecAlt N (Fin n)) : Alt (F M) (F N) n where
  app U :=
    { toFun := a.app U
      map_update_add' := (a.app U).map_update_add'
      map_update_smul' v i c x := (a.app U).map_update_smul' v i (X.secEquiv U c) x
      map_eq_zero_of_eq' := (a.app U).map_eq_zero_of_eq' }
  natural i v := (a.naturality i v).symm

def toSecAlt (a : Alt (F M) (F N) n) : M.SecAlt N (Fin n) where
  app U :=
    { toFun := a.app U
      map_update_add' := (a.app U).map_update_add'
      map_update_smul' v i c x := by
        obtain ⟨c, rfl⟩ := (X.secEquiv U).surjective c
        exact (a.app U).map_update_smul' v i c x
      map_eq_zero_of_eq' := (a.app U).map_eq_zero_of_eq' }
  naturality i v := (a.natural i v).symm

def altEquiv : M.SecAlt N (Fin n) ≃ Alt (F M) (F N) n where
  toFun := ofSecAlt
  invFun := toSecAlt
  left_inv _ := rfl
  right_inv _ := rfl

open Topology Filter

open Scheme.IdealSheafData

end BoundaryProperties

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_RestrictionInequalities
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Function
open ModSh

variable {k : Type} [Field k] {X Y : Scheme.{0}}

section

variable (π : X ⟶ Sp k) {F G H : ModSh.{0, 0, 0} X.𝒪}

/-- Sections with `k`-module structure via `π`. -/
@[expose] def S (_π : X ⟶ Sp k) (F : ModSh.{0, 0, 0} X.𝒪) :=
  F.Sections

instance instAddCommGroupS : AddCommGroup (S π F) :=
  inferInstanceAs (AddCommGroup F.Sections)

instance instModuleS : Module k (S π F) :=
  Module.compHom F.Sections π.spSections

def map (u : F.Hom G) : S π F →ₗ[k] S π G where
  toFun := u.sections
  map_add' := map_add _
  map_smul' c s := u.sections.map_smul (π.spSections c) s

/-- Dimension of global sections. -/
@[expose] def h0 (π : X ⟶ Sp k) (F : ModSh.{0, 0, 0} X.𝒪) : ℤ :=
  Module.finrank k (S π F)

theorem h0_push (j : Y ⟶ X) (M : ModSh.{0, 0, 0} Y.𝒪) :
    h0 π (j.map𝒪.pushMod M) = h0 (j ≫ π) M := by
  let c := (j.map𝒪.counitMod M).sections
  let f : S π (j.map𝒪.pushMod M) →ₗ[k] S (j ≫ π) M :=
    { toFun := c
      map_add' := map_add _
      map_smul' := by
        intro x s
        change (j.map𝒪.pushMod M).Sections at s
        change c (π.spSections x • s) = (j ≫ π).spSections x • c s
        rw [Scheme.Hom.comp_spSections]
        exact c.map_smulₛₗ .. }
  exact congrArg Int.ofNat (LinearEquiv.ofBijective f
    (j.map𝒪.isPush_counitMod M).bijective_sections).finrank_eq

end

variable (π : X ⟶ Sp k) {L B : X.Line}

/-- Dimension of global sections of a line bundle. -/
@[expose] def hd (π : X ⟶ Sp k) (L : X.Line) : ℤ :=
  h0 π L.toMod

section

variable [IsIntegral X] {s : X.Raw}

theorem reg_ne_zero_iff (hs : L.Reg s) (x : X) :
    s ≠ 0 ↔ s x ≠ 0 := by
  refine ⟨fun h h' => h (hs.eq_of_atGen_eq L.reg_zero ?_), fun h h' => h (congrFun h' x)⟩
  rw [map_zero]
  have e := (hs x).toFn
  rw [h', map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (L.coeff_ne_zero x)

end

section Restrict

variable (j : Y ⟶ X) (L : X.Line)

/-- Restrict and push forward. -/
abbrev resMod := j.map𝒪.pushMod (j.lineMap L).toMod

abbrev resMap : L.toMod.Hom (resMod j L) :=
  (j.map𝒪.mapLine L).transpose

abbrev counit := j.map𝒪.counitMod (j.lineMap L).toMod

theorem counit_resMap (y : Y) (a : X.Os (j y)) :
    counit j L y (resMap j L (j y) a) = j.mapOs y a :=
  (j.map𝒪.mapLine L).counitMod_transpose y a

variable [IsClosedImmersion j]

open IsClosedImmersion

theorem counit_bij (y : Y) : Bijective (counit j L y) :=
  (j.map𝒪.isPush_counitMod (j.lineMap L).toMod).bijective_of_isInducing
    (isClosedEmbedding j).isInducing y

theorem resMod_subsingleton {x : X} (hx : x ∉ Set.range j) :
    Subsingleton (resMod j L x) :=
  ((Map.isPush_iff_isClosedEmbedding (isClosedEmbedding j)).mp
    (j.map𝒪.isPush_counitMod (j.lineMap L).toMod)).2 x hx

theorem resMap_surj (x : X) : Surjective (resMap j L x) := by
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hx
    intro b
    obtain ⟨a, ha⟩ := j.stalkMap_surjective y (counit j L y b)
    exact ⟨a, (counit_bij j L y).1 ((counit_resMap ..).trans ha)⟩
  · exact fun _ => ⟨0, (resMod_subsingleton _ _ hx).allEq _ _⟩

theorem support_ker : (j.ker.support : Set X) = Set.range j :=
  j.support_ker.trans (isClosedEmbedding j).isClosed_range.closure_eq

theorem resMap_eq_zero (x : X) (a : X.Os x) :
    resMap j L x a = 0 ↔ a ∈ j.ker.stalk x := by
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hx
    rw [← (counit_bij j L y).1.eq_iff, counit_resMap, map_zero, j.stalk_ker]
    rfl
  · have := resMod_subsingleton j L hx
    rw [← support_ker j] at hx
    have : j.ker.stalk x = ⊤ := not_ne_iff.mp
      (mt j.ker.mem_support_iff_stalk_ne_top.mpr hx)
    rw [this]
    exact ⟨fun _ => trivial, fun _ => Subsingleton.elim ..⟩

theorem resMod_fp [IsLocallyNoetherian X] : (resMod j L).FP :=
  (j.lineMap L).fp.pushMod j

end Restrict

variable {j : Y ⟶ X} {s : X.Raw}

/-- An effective Cartier divisor cut out by a section. Supplied with
`[IsClosedImmersion j]`. -/
structure Cut (j : Y ⟶ X) (B : X.Line) (s : X.Raw)
    : Prop extends Cuts j.ker B s where
  regular : ∀ x, IsRegular (s x)

theorem exists_cut (hs : B.Reg s) (hg : ∀ x, IsRegular (s x)) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ X), IsClosedImmersion i ∧ Cut i B s := by
  obtain ⟨I, hI⟩ := Scheme.IdealSheafData.exists_ideal_line hs
  exact ⟨_, I.subschemeι, inferInstance, ⟨hs, by rwa [I.ker_subschemeι]⟩, hg⟩

theorem exists_cut_of_ne [IsIntegral X] (hs : B.Reg s) (h : s ≠ 0) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ X), IsClosedImmersion i ∧ Cut i B s :=
  exists_cut hs fun x => IsRegular.of_ne_zero ((reg_ne_zero_iff hs x).mp h)

namespace Cut

variable [IsClosedImmersion j] (hc : Cut j B s)
include hc

theorem unit_iff (x : X) : IsUnit (s x) ↔ x ∉ Set.range j := by
  rw [← support_ker]
  exact hc.toCuts.isUnit_iff

theorem ses (L : X.Line) :
    ∃ u : (L / B).toMod.Hom L.toMod, ShortExact u (resMap j L) := by
  have hr : ((L / B)⁻¹ * L).Reg s := by
    rw [inv_div, div_mul_cancel]
    exact hc.reg
  refine ⟨homOfLine s (fun x _ => hr x), ?_, ?_, resMap_surj j L⟩
  · exact fun x => (hc.regular x).right
  · intro x a
    rw [resMap_eq_zero, hc.stalk, Ideal.mem_span_singleton']
    rfl

end Cut

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_HyperplaneSections
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry for estimates on sections

* Clopen induction.
* Pure dimension bookkeeping.
* Positive-dimensional smooth connected projective varieties
  over an infinite field admit smooth, nonempty hyperplane sections.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence TopologicalSpace

variable {k : Type} [Field k] {X Y : Scheme.{0}}

variable {π : X ⟶ Sp k} {d : ℕ}

/-- Pure dimension for a smooth variety. -/
@[expose] def Pure (π : X ⟶ Sp k) (d : ℕ) : Prop :=
  ∀ x, π.rdim x = d

variable [IsProjective π] {A : X.Line}

theorem ample_of_very (ha : A.IsVeryAmple π) : A.IsAmple :=
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  ha.isAmple

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_ZeroDivisorDegree
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree of the zero divisor

On an integral projective curve (possibly singular), identify the degree of
the zero divisor of a nonzero section with the dimension of the space of
sections of any line on the zero scheme.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped ENat

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}}

variable (k) in
open IsLocalRing in
theorem length_eq_local (R : Type) [CommRing R] [IsLocalRing R]
    [Algebra k R] [Module.Finite k R] :
    Module.length R R = Module.finrank k R := by
  have : Module.Finite k (ResidueField R) := Module.Finite.trans R _
  have e : Module.length (ResidueField k) (ResidueField R) = 1 := by
    rw [← Module.length_eq_of_surjective (residue_surjective (R := k)),
      Module.length_eq_of_surjective (R := ResidueField R)
        IsAlgClosed.algebraMap_bijective_of_isIntegral.2,
      Module.length_eq_one]
  rw [← Module.length_eq_finrank, length_restrictScalars k R R, e, mul_one]

theorem reg_discrete [DiscreteTopology X] (L : X.Line) (s : X.Raw) : L.Reg s := by
  intro x
  obtain ⟨t, ht, e⟩ := L.sheets.exists_regAt (s x)
  apply ht.congr
  simpa [nhds_discrete, Filter.EventuallyEq]

omit [IsAlgClosed k] in
theorem discrete_of_dim (π : X ⟶ Sp k) [IsProjective π]
    (hdim : topologicalKrullDim X ≤ 0) :
    DiscreteTopology X ∧ Finite X := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  exact ⟨inferInstance, finite_of_compact_of_discrete⟩

variable {j : Y ⟶ X} [IsClosedImmersion j] {B : X.Line} {s : X.Raw}

omit [IsAlgClosed k] in
theorem Cut.discrete (hc : Cut j B s) (π : X ⟶ Sp k) [IsProjective π]
    (hdim : topologicalKrullDim X ≤ 1) :
    DiscreteTopology Y ∧ Finite Y := by
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hct := hc.toCuts.isCartier fun x =>
    isRegular_iff_mem_nonZeroDivisors.mp (hc.regular x)
  apply discrete_of_dim (j ≫ π)
  rw [Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun y => WithBot.coe_le_coe.mpr
    ((ENat.add_le_add_iff_right ENat.one_ne_top).mp ?_)
  rw [zero_add, ← j.coheight_of_cartier hct]
  exact WithBot.coe_le_coe.mp ((Scheme.coheight_le_dim _).trans hdim)

/-- Order of vanishing for a nonzero regular section on an integral curve. -/
@[expose] def vanishing (s : X.Raw) (x : X) : ℕ∞ :=
  Module.length (X.Os x) ((X.Os x) ⧸ Ideal.span {s x})

structure FiniteZeros (s : X.Raw) : Prop where
  length (x : X) : vanishing s x < ⊤
  finite : (Function.support (vanishing s)).Finite
  closed (x : X) (hx : vanishing s x ≠ 0) : IsClosed {x}

theorem vanishing_eq_zero (x : X) : vanishing s x = 0 ↔ IsUnit (s x) := by
  rw [vanishing, ← nonpos_iff_eq_zero, ← not_lt, Module.length_pos_iff,
    Ideal.Quotient.nontrivial_iff, not_ne_iff, Ideal.span_singleton_eq_top]

theorem support_toNat :
    Function.support (fun x => (vanishing s x).toNat) ⊆ Function.support (vanishing s) :=
  fun _ hx hv => hx (congrArg ENat.toNat hv)

namespace Cut

variable (hc : Cut j B s)
include hc

theorem support : Function.support (vanishing s) = Set.range j := by
  ext x
  rw [Function.mem_support, ne_eq, vanishing_eq_zero, hc.unit_iff, not_not]

theorem vanishing_apply (y : Y) :
    vanishing s (j y) = Module.length (Y.Os y) (Y.Os y) := by
  rw [vanishing, ← hc.stalk]
  exact j.colength_ker y

end Cut

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_CurveDegree
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree on integral curves

* Serre vanishing yields eventual equality for restriction.
* Degree (zeros of section) in terms of dimension-differences.
* Well-definedness and additivity of degree.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Filter

variable {k : Type} [Field k] {X Y : Scheme.{0}}
variable {A B L : X.Line}

variable {π : X ⟶ Sp k} [IsProjective π]

section

variable [IsIntegral X]

variable (π)
include π

/-- There is always a presentation as a difference. -/
theorem degree_spec (L : X.Line) : IsDegree L (degree L) := by
  obtain ⟨A, ha⟩ := IsProjective.exists_isVeryAmple π
  have := IsProjective.isProper π
  obtain ⟨n, hn⟩ := ((ample_of_very ha).eventually_isVeryAmple_mul L π).exists
  have he : Eff (L * A ^ n) := by rw [mul_comm]; exact hn.globallyGenerated.eff
  obtain ⟨s, hs, x, hx⟩ := he
  obtain ⟨t, ht, y, hy⟩ := ha.globallyGenerated.eff.pow n
  have hd : ∃ d, IsDegree L d :=
    ⟨_, A ^ n, s, t, hs,
      fun z => (reg_ne_zero_iff hs z).mp (fun e => hx.ne_zero (congrFun e x)),
      ht, fun z => (reg_ne_zero_iff ht z).mp (fun e => hy.ne_zero (congrFun e y)), rfl⟩
  rw [degree, dite_eq_left hd]
  exact hd.choose_spec

end

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_MorseEstimate
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A variant of the Morse inequality argument

A bundle numerically equal to a very ample is Q-effective. Instead of proving
numerical invariance of ampleness we track the leading term `μ` of the Hilbert
function and the first variation in a numerically proportional direction `L`.
These are obtained from suitable hypersurface sections, reducing calculation
to degree on curves; and they also give useful upper bounds on dimensions
by iterative slicing.

See `qEff_of_numerical` below for the final deduction.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry Filter

variable {k : Type} [Field k] {X Y : Scheme.{0}}

/-- First variation in a numerically proportional direction. -/
def Variation (π : X ⟶ Sp k) (A : X.Line) (d : ℕ) (μ : ℤ) : Prop :=
  ∀ (L : X.Line) (n : ℤ), numClass L = n • numClass A →
    Leading d (fun t => hd π (A ^ t) - hd π (A ^ t / L)) (n * μ)

structure Estimate (π : X ⟶ Sp k) (A : X.Line) (d : ℕ) (μ : ℤ) : Prop where
  pos : 0 < μ
  leading : Leading d (fun t => hd π (A ^ t)) μ
  variation {d'} : d = d'+1 → Variation π A d' μ
  bound (L : X.Line) (n : ℤ) (h : numClass L = n • numClass A) :
    hd π L ≤ μ * box d n

variable {π : X ⟶ Sp k} [IsProjective π] {A B : X.Line} {d : ℕ} {μ ν : ℤ}

variable {j : Y ⟶ X} [IsClosedImmersion j] {s : X.Raw} (ha : A.IsVeryAmple π)

variable [IsAlgClosed k] [IsIntegral X]

include ha

omit ha
variable (k)

def HasEstimate (d : ℕ) (T : Scheme.{0}) : Prop :=
  ∀ (π : T ⟶ Sp k) [IsProjective π] [Smooth π], Pure π d →
    ∀ A : T.Line, A.IsVeryAmple π → ∃ μ, Estimate π A d μ

def AllEstimate (d : ℕ) : Prop :=
  ∀ (T : Scheme.{0}) [Nonempty T], HasEstimate k d T

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_RationalEffectivity
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pseudo-effective threshold versus Q-effectivity

As a substitute for the usual theory of big cones:
* Separate a non-big bundle from big bundles working purely in the group
  of line bundles with nonnegativity given by `QEff`.
* The separating functional must be numerical by the Morse argument
  (any numerically trivial twist of a very ample bundle is Q-effective).
* It therefore gives inequalities also on limits of effective classes,
  i.e., pseudo-effective classes, by passing to the rationally generated
  real space of numerical classes.
-/

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry Additive

variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) [IsProjective π] {L H : X.Line}
include π

def candidates (L H : X.Line) : Set ℝ :=
  {t | 0 ≤ t ∧ numClass L - t • numClass H ∈ pseudoeffective X}

end OAI.NumberTheory.Vojta.Geometry.Numerical
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_StalkwiseGluing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gluing discontinuous stalkwise data

Local assignments of arbitrary raw sections, agreeing modulo regular ones,
have a gluing obstruction in H¹. This will be used for principal parts
on curves and for Chern classes.

-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.NumericalDimension

open Filter Topology OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X]
variable (A : AbSh.{0, 0} (TopSite X))
open Site

def ob (s : X → A.D0) : A.H 1 := A.clLow (cocycle A s)

end OAI.NumberTheory.Vojta.Geometry.NumericalDimension
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_CurveResidues
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.NumericalDimension

open Filter Topology AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open LineBundle Numerical
open scoped ENat

structure Curve (k : Type) [Field k] where
  C : Scheme.{0}
  [integral : IsIntegral C]
  π : C ⟶ Sp k
  [projective : IsProjective π]
  dim : topologicalKrullDim C = 1

namespace Curve

attribute [instance] integral projective

variable {k : Type} [Field k] (X : Curve k)

scoped instance instAlgebraFnC : Algebra k X.C.Fn := X.π.spFn.toAlgebra
scoped instance instAlgebraOsC (x : X.C) : Algebra k (X.C.Os x) := (X.π.spOs x).toAlgebra

local instance instIsProperπ : IsProper X.π := IsProjective.isProper _
local instance instIsNoetherianC : AlgebraicGeometry.IsNoetherian X.C := isNoetherian_of_finiteType X.π

theorem height {x : X.C} (hx : x ≠ genericPoint X.C) : Order.height x = 0 := by
  have h : x < genericPoint X.C := lt_iff_le_not_ge.mpr
    ⟨genericPoint_specializes x, fun e => hx
      (Specializes.antisymm e (genericPoint_specializes x)).eq⟩
  have h' := Order.height_strictMono h (X.π.height_lt_top _)
  have l : Order.height (genericPoint X.C) ≤ 1 :=
    WithBot.coe_le_coe.mp ((Scheme.height_le_dim _).trans_eq X.dim)
  simpa using h'.trans_le l

theorem closed {x : X.C} (hx : x ≠ genericPoint X.C) : IsClosed {x} := by
  have h := Order.height_eq_zero.mp (X.height hx)
  refine isClosed_of_closure_subset fun y hy => ?_
  have : y ≤ x := specializes_iff_mem_closure.mpr hy
  exact (Specializes.antisymm this (h this)).eq.symm

theorem nhds_generic : cofinite ≤ 𝓝 (genericPoint X.C) := by
  intro s hs
  obtain ⟨u, sub, op, hu⟩ := mem_nhds_iff.mp hs
  apply mem_of_superset _ sub
  obtain ⟨S, fin, cl, irr, eq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible op.isClosed_compl
  change uᶜ.Finite
  rw [eq]
  refine fin.sUnion fun t ht => ?_
  have g := (irr t ht).isGenericPoint_genericPoint (cl t ht)
  rw [← g.def, (X.closed _).closure_eq]
  · exact Set.finite_singleton _
  · intro e
    exact (show genericPoint X.C ∈ uᶜ from by rw [eq, ← e]; exact ⟨t, ht, g.mem⟩) hu

variable [IsAlgClosed k]
open IsLocalRing

theorem length_eq (x : X.C) (s : X.C.Os x) (hs : s ≠ 0) :
    Module.length k (X.C.Os x ⧸ Ideal.span {s}) =
      Module.length (X.C.Os x) (X.C.Os x ⧸ Ideal.span {s}) := by
  rw [length_restrictScalars k (X.C.Os x)]
  by_cases hx : x = genericPoint X.C
  · subst x
    have h : IsUnit s := show @IsUnit X.C.Fn _ s from isUnit_iff_ne_zero.mpr hs
    rw [Ideal.span_singleton_eq_top.mpr h, Module.length_eq_zero, zero_mul]
  let R := ResidueField (X.C.Os x)
  have hh := X.height hx
  rw [X.π.height_eq_trdeg, Scheme.ptRes_def, Scheme.pt.pt_map,
    X.π.pt_ptOs_sp, Sp.toRingHom_map, Sp.toRingHom_pt] at hh
  change (algebraMap k R).trdegENat = 0 at hh
  rw [RingHom.trdegENat_algebraMap, Cardinal.toENat_eq_zero] at hh
  have : Algebra.IsAlgebraic k R := trdeg_eq_zero_iff.mp hh
  have surj : Function.Surjective (algebraMap k R) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  have eq : Module.length (ResidueField k) R = 1 :=
    (Module.length_eq_of_surjective (residue_surjective (R := k))).symm.trans
      ((Module.length_eq_of_surjective surj).trans (Module.length_eq_one _ _))
  rw [eq, mul_one]

theorem fin (x : X.C) (s : X.C.Os x) (hs : s ≠ 0) :
    FiniteDimensional k (X.C.Os x ⧸ Ideal.span {s}) := by
  have : Ring.KrullDimLE 1 (X.C.Os x) := by
    rw [Ring.krullDimLE_iff, Nat.cast_one]
    exact ((ringKrullDim_stalk_eq_coheight x).le.trans
      (Scheme.coheight_le_dim x)).trans_eq X.dim
  have h : IsFiniteLength k (X.C.Os x ⧸ Ideal.span {s}) := by
    rw [← Module.length_ne_top_iff, X.length_eq x s hs, Module.length_ne_top_iff]
    exact isFiniteLength_quotient_span_singleton _ (mem_nonZeroDivisors_of_ne_zero hs)
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp h).1
  infer_instance

def loc (x : X.C) : Local k X.C.Fn where
  R := X.C.Os x
  j := { X.C.toFn x with commutes' := X.π.toFn_spOs x }
  inj := X.C.toFn_injective x
  den a := by
    obtain ⟨⟨t, s⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (X.C.Os x)) a
    refine ⟨s, nonZeroDivisors.ne_zero s.property, t, ?_⟩
    rw [mul_comm]; exact e.symm
  fin := X.fin x

theorem reg (x : X.C) (a : X.C.Fn) :
    (1 : X.C.Line).Regular x a ↔ a ∈ Set.range (X.loc x).j :=
  regular_one

theorem cof (a : X.C.Fn) :
    ∀ᶠ x in cofinite, a ∈ Set.range (X.loc x).j :=
  X.nhds_generic ((regular_genericPoint 1 a).eventually.mono fun x hx => (X.reg x a).mp hx)

/-- Diagonal map to direct sum of spaces of principal parts. -/
def diag := pp X.loc X.cof

local notation "O" => (1 : X.C.Line)

def val (p : Parts X.loc) (x : X.C) : X.C.Raw :=
  (O).extendFn ((X.loc x).lift (proj X.loc x p))

abbrev Forms := Ω[X.C.Fn⁄k]

def res (x : X.C) : X.Forms →ₗ[k] k := (X.loc x).res

def dlog (a : X.C.Fn) : X.Forms := a⁻¹ • KaehlerDifferential.D k X.C.Fn a

/-- Local contribution for a formula for the degree. It uses the raw
bundle presentation (via the coefficient relating generic and local
frames); the change vs computing with a section comes from residues
of a global rational differential and adds up to zero. -/
def weight (L : X.C.Line) (x : X.C) : k :=
  X.res x (X.dlog (L.coeff x))

end Curve

end OAI.NumberTheory.Vojta.Geometry.NumericalDimension
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_ChernClasses
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chern classes and numerical equivalence

For each line bundle take `dlog` of local frames, representing a cohomology
class in H¹ of the cotangent sheaf. Any linear relation over the base field
on those classes restricts on each test curve and, taking residues,
yields a relation on degrees. Thus in characteristic zero, classes independent
in N¹ give independent cohomology classes. This proves finite dimensionality
by projectivity and coherence.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.NumericalDimension

open Filter Topology AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open LineBundle Numerical
open scoped _root_.OAI.NumberTheory.Vojta.Geometry.NumericalDimension.Curve

variable {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Sp k)

abbrev fam : LogFam (.units (Sp k)) := ⟨.units X, LogSch.unitsMap π⟩
abbrev cot : ModSh X.𝒪 := (fam π).diff.omega
abbrev D (x : X) : Diff (Prelog.units (X.Os x)) := (fam π).diff.stalk x

def d (a : X.Raw) : (cot π).Raw := fun x => (D π x).dx (a x)

def dl (a : X.Rawˣ) : (cot π).Raw := (a⁻¹ : X.Rawˣ).val • d π a

def fr (L : X.Line) (x : X) := (L.exists_frame x).choose

def ch (L : X.Line) (x : X) : (cot π).Raw := dl π (fr L x)

lemma scalar (y : Sp k) (a : (Sp k).Os y) : ∃ c : k, Sp.raw c y = a := by
  obtain ⟨s, h, e⟩ := (Sp k).𝒪.exists_regAt a
  obtain ⟨c, rfl⟩ := Sp.exists_raw s
    (fun z _ => by rw [Subsingleton.elim z y]; exact (Sp k).regAt_𝒪.mp h)
  exact ⟨c, e⟩

abbrev pre (x : X) := (fam π).π.log.stalk x

lemma strict (x : X) : (pre π x).IsStrict := LogSch.unitsMap_strict π x

@[elab_as_elim]
lemma diff_ind {x : X} {P : cot π x → Prop} (w : cot π x)
    (dx : ∀ a, P ((D π x).dx a))
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (c : X.𝒪 x) a, P a → P (c • a)) :
    P w := by
  obtain ⟨u, rfl⟩ := (Diff.rel_ordinary_bijective (strict π x)).2 w
  refine Diff.triv_induction u ?_ ?_ ?_
  · intro a; rw [Diff.Allows.omegaMap_dx]; exact dx a
  · intro u v hu hv; rw [map_add]; exact add _ _ hu hv
  · intro c u hu; rw [LinearMap.map_smulₛₗ]; exact smul _ _ hu

section Restrict

variable (C : Curve k) (j : C.C ⟶ X)

def ev : X.Raw →+* C.C.Fn := C.C.atGen.comp j.rawMap

def ξ := j (genericPoint C.C)

def bar : X.Os (ξ C j) →+* C.C.Fn := j.mapOs _

variable (hj : j ≫ π = C.π)
include hj

lemma ev_scalar (c : k) :
    ev C j (π.spCoord c) = algebraMap k C.C.Fn c := by
  change C.C.atGen (j.rawMap _) = _
  rw [← j.comp_spCoord, hj]; rfl

lemma lift_exists :
    ∃ u : cot π (ξ C j) →ₛₗ[bar C j] C.Forms,
      ∀ a, u ((D π _).dx a) = KaehlerDifferential.D k _ (bar C j a) := by
  have h : (Diff.rel (pre π (ξ C j))).IsOrd (bar C j)
      (fun a => KaehlerDifferential.D k _ (bar C j a)) := by
    constructor
    · intros; rw [map_add, map_add]
    · intros; rw [map_mul, Derivation.leibniz]
    · rintro _ ⟨a, rfl⟩
      obtain ⟨c, rfl⟩ := scalar _ a
      change KaehlerDifferential.D k _ (ev C j (π.spCoord c)) = _
      rw [ev_scalar π C j hj, Derivation.map_algebraMap]
    · intro _ _ _ _ h; exact h.elim
  obtain ⟨τ, hτ⟩ := h.rel_lift (strict π _)
  exact ⟨hτ.lift, hτ.lift_dx⟩

def υ : (cot π).Raw →+ C.Forms where
  toFun w := (lift_exists π C j hj).choose (w _)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

end Restrict

end OAI.NumberTheory.Vojta.Geometry.NumericalDimension
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_Numerical
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical equivalence and pseudoeffectivity -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}}
variable {L L' : X.Line} {M N : X.Modules}

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable (π : X ⟶ sp k) [IsIntegral X] [IsProjective π]

attribute [local instance] IsProjective.of_isClosedImmersion

include π

def slopes' (L H : X.Line) : Set ℝ :=
  {t | 0 ≤ t ∧ Geometry.numClass L - t • Geometry.numClass H ∈ Geometry.pseudoeffective X}

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Lang_CurveDegree
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degrees on curves

Geometry lemmas for the specialization argument. In particular:
* proper closed boundaries on smooth projective curves in
  characteristic zero are SNC (here deduced using log resolution);
* a nonzero section cannot vanish at a closed point of degree exceeding
  the geometric degree of the bundle.
-/

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry.Lang
open Numerical

attribute [local instance low] IsProjective.isProper

variable {k : Type} [Field k] {C : Scheme.{0}}
variable (c : C ⟶ Sp k)

/-- Geometric degree on the curve. -/
noncomputable def geomDegree (L : C.Line) : ℤ :=
  _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.degree ((geomProj c).lineMap L)

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

end OAI.NumberTheory.Vojta.Geometry.Lang
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Lang_Specialization
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Theorem C: specialization

Pass from the variety over the function field to the marked total
space over the curve; points become sections. One dense open on the
base suffices to control boundary avoidance and admissibility of
specializations, via spreading out.

Choose a sufficiently high-degree closed point in that open: by
`one_point` evaluation there is injective on these sections and lands
outside the exceptional set. Applying the induction hypothesis to
the fibre gives finiteness.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry.Lang

/-! ### Enlarging rings -/

variable {K : Type} [Field K] {A : Type} [CommRing A]

variable [Algebra.FiniteType ℤ A]

variable {X M F : Scheme.{0}}

/-! ### Controlling specializations -/

variable {C Z : Scheme.{0}}

/-- On a given open, the sections avoid B and yield admissible points in fibres. -/
structure Control (π : Z ⟶ C) (B : Set Z) (H : Set (C ⟶ Z)) (U : C.Opens) :
    Prop where
  avoid : ∀ f ∈ H, ∀ x ∈ U, f x ∉ B
  adm {L : Type} [Field L] [Algebra.EssFiniteType ℤ L] (t : Sp L ⟶ U.toScheme)
    {W : Scheme.{0}} {j : W ⟶ Z} {q : W ⟶ Sp L}
    (sq : IsPullback j q π (t ≫ U.ι)) {Q : Set (Sp L ⟶ W)}
    (rat : ∀ x ∈ Q, x ≫ q = 𝟙 _)
    (values : ∀ x ∈ Q, ∃ f ∈ H, x ≫ j = t ≫ U.ι ≫ f) :
    Admissible q (j ⁻¹' B) Q

/-! ### Finiteness in fibres -/

/-! ### Induction step -/

end OAI.NumberTheory.Vojta.Geometry.Lang
end


