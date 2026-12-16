-- Prove2me | Definitions.hex_d2.hex_7b.Def_OAIQ844VE298
-- name    : OAIQ844VE298
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:12:34.722059+00:00
-- url     : https://prove2.me/theorems/d27bd323-4cd1-5358-a9f3-82b1d017a5b1
-- title:
--   Definitions bundle OAIQ844VE298 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 609 declarations of OpenAI's Lean: 541 definitions and 68 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_62`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_63`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.ec49189_2943_1_64`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1000`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1001`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1003`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1005`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1011`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1018`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1020`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1022`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1023`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1025`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1040`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1041`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1046`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1047`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1048`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1049`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1052`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1053`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1054`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1055`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1057`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1058`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1061`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1062`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1063`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1064`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1065`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1066`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1067`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1077`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1078`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1079`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1080`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1081`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1082`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1089`, `OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.ec24948_3334_1_1090` and 501 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_AffinePresentation`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/AffinePresentation.lean), [`EffectiveVojta_HeightEncoding`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HeightEncoding.lean), [`EffectiveVojta_HerbrandSearch_Computability`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HerbrandSearch/Computability.lean), [`EffectiveVojta_Obstruction_ProbeBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeBounds.lean), [`EffectiveVojta_Obstruction_TaylorProbes`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TaylorProbes.lean), [`EffectiveVojta_Transfer_GaloisAction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Transfer/GaloisAction.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE274`, `OAIQ844VE275`, `OAIQ844VE277`, `OAIQ844VE278`, `OAIQ844VE281`, `OAIQ844VE282`, `OAIQ844VE284`, `OAIQ844VE285` and `OAIQ844VE286` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE310`, `OAIQ844VE311` and `OAIQ844VE312`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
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
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.MinimalAxioms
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
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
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
import Mathlib.Analysis.Polynomial.CauchyBound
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
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Closure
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
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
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
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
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
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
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
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_b2.hex_7d.Def_OAIQ844VE274
import Definitions.hex_f6.hex_28.Def_OAIQ844VE275
import Definitions.hex_f6.hex_9d.Def_OAIQ844VE277
import Definitions.hex_30.hex_f2.Def_OAIQ844VE278
import Definitions.hex_69.hex_84.Def_OAIQ844VE281
import Definitions.hex_89.hex_d4.Def_OAIQ844VE282
import Definitions.hex_05.hex_47.Def_OAIQ844VE284
import Definitions.hex_e9.hex_64.Def_OAIQ844VE285
import Definitions.hex_57.hex_29.Def_OAIQ844VE286

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HeightEncoding
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding heights from graph equations and local sections

Each of the two line bundles is presented by a pair of generating
systems. For each system, `Via.Valid` uses a cover of the preimage of
the source patch, graph equations for the lift, and tuples presenting
the projective map. `ViaHeight` combines the data for a pair. Conversion
to the height code is primitive recursive.

These presentations exist for each source patch. For the identity
modification one may give the tuples directly on that patch.
`Routes.Valid.realizes` also allows local recipes for the lift.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}
variable {f : Y ⟶ X} {a : Patch π} {α : K} {G : Generator Y}

namespace ViaHeight

variable {L : Y.Modules}

def Valid (P : Presentation L) (f : Y ⟶ X) (a : Patch π) (α : K) (v : ViaHeight) : Prop :=
  Via.Valid (f ≫ π) f a α P.pos.map (Equiv.refl _) v.1 ∧
  Via.Valid (f ≫ π) f a α P.neg.map (Equiv.refl _) v.2

def compile (n : ℕ) (v : ViaHeight) : HeightCode :=
  (Via.compile n v.1, Via.compile n v.2)

end ViaHeight

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_AffinePresentation
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From affine presentations to solver inputs

The compiler is primitive recursive on codes for graph equations, local section
tuples and contact data. Every valid presentation compiles to an encoding of
the same problem. Such presentations exist for every problem.
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

namespace Source

-- Large product
set_option synthInstance.maxSize 1000

section Contact

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}

def GoodContact (c : Contact π D) (a : Patch π) (α : K) (v : ModelInput ⊕ HomInput) : Prop :=
  match c, v with
  | .inl m, .inl i => ModelInput.Valid m a α i
  | .inr m, .inr i => HomInput.Valid m a α i
  | _, _ => False

attribute [local irreducible] Primrec

end Contact

def Good (P : Problem) (α : P.K) (a : Patch P.π) (i : Item) : Prop :=
  i.1.Encodes α a ∧
  ViaHeight.Valid P.hKD P.f a α i.2.1 ∧
  ViaHeight.Valid P.hA P.f a α i.2.2.1 ∧
  GoodContact P.contact a α i.2.2.2

/-- Meaning that `s` presents this problem instance. -/
def Valid (P : Problem) (α : P.K) (s : Source) : Prop :=
  s.1.1.Represents α ∧ s.2.1 = P.b ∧ s.2.2.val = P.ε ∧
    List.Forall₂ (Good P α) P.patches s.1.2

def compileItem (i : Item) : EqPatch × Packet :=
  (i.1, ViaHeight.compile i.1.1 i.2.1, ViaHeight.compile i.1.1 i.2.2.1,
    compileContact i.1.1 i.2.2.2)

/-- Compile from this format to the more general format. -/
def compile (s : Source) : Input :=
  ((s.1.1, s.1.2.map compileItem), s.2)

end Source

end OAI.NumberTheory.EffectiveVojta
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Computability
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness and computability of the validity test

For fixed theory, query and clock the test is computable uniformly in the
numeric parameters and the stage cutoff.
-/

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch

open OAI.NumberTheory.Transcendence.Effective
open Herbrand

/-! ## Effective operations on tests -/

/-! ## Computing ground terms -/

/-! ## Game and goals -/

@[reducible] noncomputable def ec49189_2943_1_62 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec49189_2943_1_59 OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_meet

@[reducible] noncomputable def ec49189_2943_1_63 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_57 ec49189_2943_1_7

@[reducible] noncomputable def ec49189_2943_1_64 :
    OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec49189_2943_1_63

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TaylorProbes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLinearOrderZ _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taylor probes

We specialize the integer probes used in the bounded-degree Vojta inequality.
The two blocks have different multipliers and degree bounds. The final
obstruction uses only a subset of the Taylor columns.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (Plan J)
open OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

variable (T : ℕ)

theorem ec96553_4398_1_885 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec96553_4398_1_518) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec96553_4398_1_518 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.hC g) ec96553_4398_1_883

theorem ec96553_4398_1_904 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_790 g) (Nat.add ec96553_4398_1_493 ec96553_4398_1_583) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_797 g ec96553_4398_1_493 ec96553_4398_1_583 Bool.false Bool.false (ec96553_4398_1_796 g ec96553_4398_1_467 Bool.false (nat_lit 63) (ec96553_4398_1_795 g ec96553_4398_1_36 ec96553_4398_1_112 ec96553_4398_1_371 ec96553_4398_1_276 (ec96553_4398_1_787 g ec96553_4398_1_96 ec96553_4398_1_36 (ec96553_4398_1_755 g) (ec96553_4398_1_791 g)) (ec96553_4398_1_881 g) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec96553_4398_1_108 ec96553_4398_1_490 (Nat.add ec96553_4398_1_406 ec96553_4398_1_429) ec96553_4398_1_36 ec96553_4398_1_112 (ec96553_4398_1_119 ec96553_4398_1_52) ec96553_4398_1_161 (ec96553_4398_1_533 ec96553_4398_1_52 ec96553_4398_1_36 ec96553_4398_1_395 ec96553_4398_1_535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM ec96553_4398_1_539 ec96553_4398_1_83 ec96553_4398_1_161 (ec96553_4398_1_533 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec96553_4398_1_788)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_4398_1_539 ec96553_4398_1_406 ec96553_4398_1_429 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_4398_1_539 ec96553_4398_1_83 ec96553_4398_1_35 ec96553_4398_1_180 ec96553_4398_1_258 (ec96553_4398_1_537 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec96553_4398_1_788) (ec96553_4398_1_533 ec96553_4398_1_16 ec96553_4398_1_35 ec96553_4398_1_252 ec96553_4398_1_729) ec96553_4398_1_747) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq ec96553_4398_1_539 ec96553_4398_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec96553_4398_1_35) ec96553_4398_1_287 ec96553_4398_1_242 (ec96553_4398_1_537 ec96553_4398_1_52 ec96553_4398_1_36 ec96553_4398_1_395 ec96553_4398_1_535) (ec96553_4398_1_537 ec96553_4398_1_16 ec96553_4398_1_35 ec96553_4398_1_252 ec96553_4398_1_729) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.true (nat_lit 2))))))) (ec96553_4398_1_796 g ec96553_4398_1_566 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_4398_1_790 g) (ec96553_4398_1_649 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_4398_1_561 g) ec96553_4398_1_36) ec96553_4398_1_289 ec96553_4398_1_507 (ec96553_4398_1_787 g ec96553_4398_1_4 (ec96553_4398_1_649 g) ec96553_4398_1_236 (ec96553_4398_1_871 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_4398_1_790 g) (ec96553_4398_1_561 g) ec96553_4398_1_36 ec96553_4398_1_339 ec96553_4398_1_365 (ec96553_4398_1_789 g ec96553_4398_1_58 (ec96553_4398_1_561 g) (ec96553_4398_1_701 g) (ec96553_4398_1_860 g)) (ec96553_4398_1_789 g ec96553_4398_1_96 ec96553_4398_1_36 (ec96553_4398_1_755 g) (ec96553_4398_1_791 g))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec96553_4398_1_648 g) (ec96553_4398_1_553 g) Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec96553_4398_1_553 g) ec96553_4398_1_407 Bool.false (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec96553_4398_1_380 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))) (@Eq.refl.{1} Bool Bool.true)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_4398_1_487 g) (ec96553_4398_1_555 g) ((ec96553_4398_1_475 g).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec96553_4398_1_46 (ec96553_4398_1_529 g) (Nat.add ec96553_4398_1_332 ec96553_4398_1_386) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_4398_1_458 g) (nat_lit 0) (ec96553_4398_1_75 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec96553_4398_1_570 g)) (ec96553_4398_1_565 g (nat_lit 1) (ec96553_4398_1_458 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec96553_4398_1_753 g)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_570 g) ec96553_4398_1_332 ec96553_4398_1_386 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_570 g) ec96553_4398_1_251 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_4398_1_570 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (nat_lit 0) ec96553_4398_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_4398_1_570 g)) (ec96553_4398_1_564 g ec96553_4398_1_23 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec96553_4398_1_510 g) (ec96553_4398_1_563 g)) (ec96553_4398_1_884 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_4398_1_570 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g)) (ec96553_4398_1_458 g) ec96553_4398_1_254 ec96553_4398_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_570 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) ec96553_4398_1_191 (nat_lit 4) (ec96553_4398_1_565 g ec96553_4398_1_23 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (ec96553_4398_1_510 g) (ec96553_4398_1_563 g))) (ec96553_4398_1_564 g (nat_lit 1) (ec96553_4398_1_458 g) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec96553_4398_1_753 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec96553_4398_1_458 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 0) (ec96553_4398_1_446 g)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec96553_4398_1_555 g) (ec96553_4398_1_487 g) (ec96553_4398_1_749 g))))))

theorem ec96553_4398_1_905 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_513 ec96553_4398_1_550) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_850 g a ec96553_4398_1_523 (ec96553_4398_1_40 g) ec96553_4398_1_513 ec96553_4398_1_550 (ec96553_4398_1_843 g a ec96553_4398_1_175 ec96553_4398_1_523 (ec96553_4398_1_636 g a) (ec96553_4398_1_894 g a)) (ec96553_4398_1_890 g a) (ec96553_4398_1_885 g)

theorem ec96553_4398_1_906 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_546 ec96553_4398_1_522) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_850 g a (ec96553_4398_1_402 g) (ec96553_4398_1_31 g) ec96553_4398_1_546 ec96553_4398_1_522 (ec96553_4398_1_843 g a ec96553_4398_1_334 (ec96553_4398_1_402 g) (ec96553_4398_1_819 g a) (ec96553_4398_1_891 g a)) (ec96553_4398_1_845 g a ec96553_4398_1_245 (ec96553_4398_1_31 g) (ec96553_4398_1_734 g a) (ec96553_4398_1_893 g a)) (ec96553_4398_1_887 g)

theorem ec96553_4398_1_907 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.mul (Nat.succ (nat_lit 12671)) ec96553_4398_1_672) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_853 g a ec96553_4398_1_672 Bool.false (nat_lit 12671) (ec96553_4398_1_905 g a)

theorem ec96553_4398_1_909 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.mul (Nat.succ (nat_lit 127)) ec96553_4398_1_673) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_853 g a ec96553_4398_1_673 Bool.false (nat_lit 127) (ec96553_4398_1_906 g a)

theorem ec96553_4398_1_910 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) ec96553_4398_1_687 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_685 ec96553_4398_1_687) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_847 g a ec96553_4398_1_685 ec96553_4398_1_687 Bool.false Bool.false (ec96553_4398_1_907 g a)

theorem ec96553_4398_1_926 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_657 g) (Nat.add ec96553_4398_1_430 ec96553_4398_1_459) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_912 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_657 g) ec96553_4398_1_420 Bool.false (nat_lit 63) (ec96553_4398_1_663 g ec96553_4398_1_523 (ec96553_4398_1_40 g) ec96553_4398_1_230 ec96553_4398_1_314 (ec96553_4398_1_660 g ec96553_4398_1_15 ec96553_4398_1_523 ec96553_4398_1_249 (ec96553_4398_1_817 g)) (ec96553_4398_1_655 g ec96553_4398_1_57 (ec96553_4398_1_40 g) ec96553_4398_1_591 (ec96553_4398_1_658 g)) (ec96553_4398_1_885 g)))

theorem ec96553_4398_1_927 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec96553_4398_1_121 (ec96553_4398_1_85 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_152 (ec96553_4398_1_641 g) (Nat.add ec96553_4398_1_430 ec96553_4398_1_459) ec96553_4398_1_121 (ec96553_4398_1_85 g) ec96553_4398_1_255 (Nat.mul (nat_lit 64) ec96553_4398_1_298) (ec96553_4398_1_665 g ec96553_4398_1_83 ec96553_4398_1_162 (nat_lit 2125) (ec96553_4398_1_655 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec96553_4398_1_835 g))) (ec96553_4398_1_661 g (ec96553_4398_1_40 g) ec96553_4398_1_298 (nat_lit 64) (ec96553_4398_1_660 g ec96553_4398_1_57 (ec96553_4398_1_40 g) ec96553_4398_1_591 (ec96553_4398_1_658 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec96553_4398_1_926 g)

theorem ec96553_4398_1_928 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_606 g) (Nat.add ec96553_4398_1_226 ec96553_4398_1_352) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_4398_1_606 g) ec96553_4398_1_121 (ec96553_4398_1_85 g) ec96553_4398_1_226 ec96553_4398_1_352 (ec96553_4398_1_620 g ec96553_4398_1_83 ec96553_4398_1_201 (nat_lit 2125) (ec96553_4398_1_607 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 875856)) (ec96553_4398_1_824 g))) (ec96553_4398_1_621 g (ec96553_4398_1_40 g) ec96553_4398_1_299 (nat_lit 64) (ec96553_4398_1_603 g ec96553_4398_1_62 (ec96553_4398_1_40 g) (ec96553_4398_1_521 g) (ec96553_4398_1_612 g))) (ec96553_4398_1_927 g)

theorem ec96553_4398_1_929 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_606 g) (Nat.mul (Nat.succ (nat_lit 99)) ec96553_4398_1_449) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_619 g ec96553_4398_1_449 Bool.false (nat_lit 99) (ec96553_4398_1_928 g)

theorem ec96553_4398_1_930 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_606 g) ec96553_4398_1_477 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_606 g) (Nat.add ec96553_4398_1_481 ec96553_4398_1_477) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_606 g) ec96553_4398_1_481 ec96553_4398_1_477 Bool.false Bool.false (ec96553_4398_1_929 g)

theorem ec96553_4398_1_931 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_681 g) (Nat.add ec96553_4398_1_317 ec96553_4398_1_388) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_689 g ec96553_4398_1_121 (ec96553_4398_1_85 g) ec96553_4398_1_317 ec96553_4398_1_388 (ec96553_4398_1_713 g (nat_lit 2125) (ec96553_4398_1_865 g)) (ec96553_4398_1_684 g (ec96553_4398_1_40 g) ec96553_4398_1_367 (nat_lit 64) (ec96553_4398_1_678 g ec96553_4398_1_89 (ec96553_4398_1_40 g) (ec96553_4398_1_617 g) (ec96553_4398_1_679 g))) (ec96553_4398_1_927 g)

theorem ec96553_4398_1_932 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_681 g) ec96553_4398_1_691 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_681 g) (Nat.add ec96553_4398_1_502 ec96553_4398_1_691) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_686 g ec96553_4398_1_502 ec96553_4398_1_691 Bool.false Bool.false (ec96553_4398_1_931 g)

theorem ec96553_4398_1_933 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_606 g) (Nat.add ec96553_4398_1_481 ec96553_4398_1_477) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_930 g (ec96553_4398_1_619 g ec96553_4398_1_453 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_4398_1_606 g) (ec96553_4398_1_80 g) (ec96553_4398_1_402 g) ec96553_4398_1_335 ec96553_4398_1_260 (ec96553_4398_1_620 g (ec96553_4398_1_40 g) ec96553_4398_1_296 (nat_lit 100) (ec96553_4398_1_607 g ec96553_4398_1_62 (ec96553_4398_1_40 g) (ec96553_4398_1_521 g) (ec96553_4398_1_612 g))) (ec96553_4398_1_603 g ec96553_4398_1_25 (ec96553_4398_1_402 g) ec96553_4398_1_223 (ec96553_4398_1_780 g)) (ec96553_4398_1_330 g)))

theorem ec96553_4398_1_935 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec96553_4398_1_120 (ec96553_4398_1_412 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 875856) ec96553_4398_1_95 (ec96553_4398_1_573 g) (Nat.add ec96553_4398_1_481 ec96553_4398_1_477) ec96553_4398_1_120 (ec96553_4398_1_412 g) (Nat.mul (nat_lit 53125) ec96553_4398_1_199) (Nat.mul (nat_lit 16) ec96553_4398_1_257) (ec96553_4398_1_621 g ec96553_4398_1_83 ec96553_4398_1_199 (nat_lit 53125) (ec96553_4398_1_603 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 875856)) (ec96553_4398_1_824 g))) (ec96553_4398_1_620 g (ec96553_4398_1_402 g) ec96553_4398_1_257 (nat_lit 16) (ec96553_4398_1_607 g ec96553_4398_1_25 (ec96553_4398_1_402 g) ec96553_4398_1_223 (ec96553_4398_1_780 g))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec96553_4398_1_933 g)

theorem ec96553_4398_1_936 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_605 g) (Nat.add ec96553_4398_1_221 ec96553_4398_1_355) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_622 g ec96553_4398_1_120 (ec96553_4398_1_412 g) ec96553_4398_1_221 ec96553_4398_1_355 (ec96553_4398_1_623 g ec96553_4398_1_83 ec96553_4398_1_190 (nat_lit 53125) (ec96553_4398_1_602 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec96553_4398_1_821 g))) (ec96553_4398_1_624 g (ec96553_4398_1_402 g) ec96553_4398_1_286 (nat_lit 16) (ec96553_4398_1_615 g ec96553_4398_1_55 (ec96553_4398_1_402 g) (ec96553_4398_1_396 g) (ec96553_4398_1_610 g))) (ec96553_4398_1_935 g)

theorem ec96553_4398_1_937 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_605 g) ec96553_4398_1_457 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_605 g) (Nat.add ec96553_4398_1_450 ec96553_4398_1_457) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_605 g) ec96553_4398_1_450 ec96553_4398_1_457 Bool.false Bool.false (ec96553_4398_1_936 g)

theorem ec96553_4398_1_938 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_605 g) (Nat.add ec96553_4398_1_450 ec96553_4398_1_457) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_937 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_605 g) ec96553_4398_1_431 Bool.false (nat_lit 15) (ec96553_4398_1_622 g (ec96553_4398_1_402 g) (ec96553_4398_1_31 g) ec96553_4398_1_318 ec96553_4398_1_267 (ec96553_4398_1_602 g ec96553_4398_1_55 (ec96553_4398_1_402 g) (ec96553_4398_1_396 g) (ec96553_4398_1_610 g)) (ec96553_4398_1_615 g ec96553_4398_1_29 (ec96553_4398_1_31 g) ec96553_4398_1_275 (ec96553_4398_1_781 g)) (ec96553_4398_1_887 g)))

theorem ec96553_4398_1_939 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec96553_4398_1_120 (ec96553_4398_1_82 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_575 g) (Nat.add ec96553_4398_1_450 ec96553_4398_1_457) ec96553_4398_1_120 (ec96553_4398_1_82 g) ec96553_4398_1_241 (Nat.mul (nat_lit 16) ec96553_4398_1_269) (ec96553_4398_1_624 g ec96553_4398_1_83 ec96553_4398_1_178 (nat_lit 53125) (ec96553_4398_1_615 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec96553_4398_1_821 g))) (ec96553_4398_1_623 g (ec96553_4398_1_31 g) ec96553_4398_1_269 (nat_lit 16) (ec96553_4398_1_602 g ec96553_4398_1_29 (ec96553_4398_1_31 g) ec96553_4398_1_275 (ec96553_4398_1_781 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec96553_4398_1_938 g)

theorem ec96553_4398_1_940 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_685 ec96553_4398_1_687) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_910 g a (ec96553_4398_1_909 g a)

theorem ec96553_4398_1_942 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_681 g) (Nat.add ec96553_4398_1_502 ec96553_4398_1_691) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_932 g (ec96553_4398_1_686 g ec96553_4398_1_499 ec96553_4398_1_584 Bool.false Bool.false (ec96553_4398_1_683 g ec96553_4398_1_472 Bool.false (nat_lit 63) (ec96553_4398_1_689 g ec96553_4398_1_122 ec96553_4398_1_34 ec96553_4398_1_322 ec96553_4398_1_347 (ec96553_4398_1_713 g (nat_lit 2) (ec96553_4398_1_865 g)) (ec96553_4398_1_678 g ec96553_4398_1_65 ec96553_4398_1_34 (ec96553_4398_1_560 g) (ec96553_4398_1_820 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec96553_4398_1_110 ec96553_4398_1_486 (Nat.add ec96553_4398_1_434 ec96553_4398_1_454) ec96553_4398_1_122 ec96553_4398_1_34 (Nat.mul (nat_lit 2) ec96553_4398_1_187) (ec96553_4398_1_128 ec96553_4398_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec96553_4398_1_536 ec96553_4398_1_83 ec96553_4398_1_187 (nat_lit 2) (ec96553_4398_1_543 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec96553_4398_1_786)) (ec96553_4398_1_541 ec96553_4398_1_23 ec96553_4398_1_34 ec96553_4398_1_222 ec96553_4398_1_728) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec96553_4398_1_536 ec96553_4398_1_434 ec96553_4398_1_454 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec96553_4398_1_536 ec96553_4398_1_413 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec96553_4398_1_536 ec96553_4398_1_83 ec96553_4398_1_35 ec96553_4398_1_157 ec96553_4398_1_290 (ec96553_4398_1_541 (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec96553_4398_1_786) (ec96553_4398_1_543 ec96553_4398_1_46 ec96553_4398_1_35 ec96553_4398_1_400 ec96553_4398_1_527) ec96553_4398_1_747)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec96553_4398_1_536 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec96553_4398_1_35) ec96553_4398_1_34 ec96553_4398_1_356 ec96553_4398_1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec96553_4398_1_536 ec96553_4398_1_35 ec96553_4398_1_301 (nat_lit 2) (ec96553_4398_1_541 ec96553_4398_1_46 ec96553_4398_1_35 ec96553_4398_1_400 ec96553_4398_1_527)) (ec96553_4398_1_543 ec96553_4398_1_23 ec96553_4398_1_34 ec96553_4398_1_222 ec96553_4398_1_728) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 4) (nat_lit 2) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))))))) (ec96553_4398_1_683 g ec96553_4398_1_568 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec96553_4398_1_681 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec96553_4398_1_40 g) ec96553_4398_1_34) (ec96553_4398_1_479 g) ec96553_4398_1_511 ec96553_4398_1_288 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec96553_4398_1_681 g) (ec96553_4398_1_40 g) ec96553_4398_1_34 ec96553_4398_1_368 ec96553_4398_1_358 (ec96553_4398_1_676 g ec96553_4398_1_89 (ec96553_4398_1_40 g) (ec96553_4398_1_617 g) (ec96553_4398_1_679 g)) (ec96553_4398_1_676 g ec96553_4398_1_65 ec96553_4398_1_34 (ec96553_4398_1_560 g) (ec96553_4398_1_820 g))) (ec96553_4398_1_678 g ec96553_4398_1_13 (ec96553_4398_1_479 g) ec96553_4398_1_227 (ec96553_4398_1_839 g)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec96553_4398_1_458 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) Bool.false (nat_lit 4) (nat_lit 1) (ec96553_4398_1_446 g) (@Eq.refl.{1} Bool Bool.true)).1 (ec96553_4398_1_884 g)))))

theorem ec96553_4398_1_944 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_745 g a) (Nat.add ec96553_4398_1_221 ec96553_4398_1_293) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_4398_1_745 g a) ec96553_4398_1_120 (ec96553_4398_1_82 g) ec96553_4398_1_221 ec96553_4398_1_293 (ec96553_4398_1_748 g a ec96553_4398_1_83 ec96553_4398_1_190 (nat_lit 53125) (ec96553_4398_1_744 g a (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec96553_4398_1_859 g a))) (ec96553_4398_1_746 g a (ec96553_4398_1_31 g) ec96553_4398_1_267 (nat_lit 16) (ec96553_4398_1_742 g a ec96553_4398_1_29 (ec96553_4398_1_31 g) ec96553_4398_1_275 (ec96553_4398_1_837 g a))) (ec96553_4398_1_939 g)

theorem ec96553_4398_1_945 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_745 g a) ec96553_4398_1_461 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_745 g a) (Nat.add ec96553_4398_1_428 ec96553_4398_1_461) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_745 g a) ec96553_4398_1_428 ec96553_4398_1_461 Bool.false Bool.true (ec96553_4398_1_944 g a)

theorem ec96553_4398_1_946 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) ec96553_4398_1_807 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_844 g a) (Nat.add ec96553_4398_1_783 ec96553_4398_1_807) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_847 g a ec96553_4398_1_783 ec96553_4398_1_807 Bool.false Bool.true (ec96553_4398_1_940 g a)

theorem ec96553_4398_1_947 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE ec96553_4398_1_133 (ec96553_4398_1_497 g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9780) ec96553_4398_1_149 (ec96553_4398_1_646 g) (Nat.add ec96553_4398_1_502 ec96553_4398_1_691) ec96553_4398_1_133 (ec96553_4398_1_497 g) (Nat.mul (nat_lit 2253) ec96553_4398_1_233) (Nat.mul (nat_lit 64) ec96553_4398_1_328) (ec96553_4398_1_684 g ec96553_4398_1_83 ec96553_4398_1_233 (nat_lit 2253) (ec96553_4398_1_678 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9780)) (ec96553_4398_1_861 g))) (ec96553_4398_1_688 g (ec96553_4398_1_479 g) ec96553_4398_1_328 (nat_lit 64) (ec96553_4398_1_676 g ec96553_4398_1_13 (ec96553_4398_1_479 g) ec96553_4398_1_227 (ec96553_4398_1_839 g))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec96553_4398_1_942 g)

theorem ec96553_4398_1_948 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_704 g) (Nat.add ec96553_4398_1_264 ec96553_4398_1_310) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_4398_1_704 g) ec96553_4398_1_133 (ec96553_4398_1_497 g) ec96553_4398_1_264 ec96553_4398_1_310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_704 g) ec96553_4398_1_83 ec96553_4398_1_158 (nat_lit 2253) (ec96553_4398_1_709 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9524)) (ec96553_4398_1_854 g))) (ec96553_4398_1_710 g (ec96553_4398_1_479 g) ec96553_4398_1_265 (nat_lit 64) (ec96553_4398_1_705 g ec96553_4398_1_10 (ec96553_4398_1_479 g) ec96553_4398_1_256 (ec96553_4398_1_827 g))) (ec96553_4398_1_947 g)

theorem ec96553_4398_1_949 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_704 g) ec96553_4398_1_460 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_704 g) (Nat.add ec96553_4398_1_422 ec96553_4398_1_460) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_704 g) ec96553_4398_1_422 ec96553_4398_1_460 Bool.false Bool.false (ec96553_4398_1_948 g)

theorem ec96553_4398_1_950 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_704 g) (Nat.add ec96553_4398_1_422 ec96553_4398_1_460) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_949 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_704 g) ec96553_4398_1_433 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_4398_1_704 g) (ec96553_4398_1_503 g) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec96553_4398_1_479 g)) ec96553_4398_1_320 ec96553_4398_1_243 (ec96553_4398_1_709 g ec96553_4398_1_49 (ec96553_4398_1_503 g) (ec96553_4398_1_559 g) (ec96553_4398_1_706 g)) (ec96553_4398_1_709 g ec96553_4398_1_10 (ec96553_4398_1_479 g) ec96553_4398_1_256 (ec96553_4398_1_827 g)) (ec96553_4398_1_475 g).1))

theorem ec96553_4398_1_952 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec96553_4398_1_516 g) ec96553_4398_1_186 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_183 (ec96553_4398_1_697 g) (Nat.add ec96553_4398_1_422 ec96553_4398_1_460) (ec96553_4398_1_516 g) ec96553_4398_1_186 (Nat.mul (nat_lit 64) ec96553_4398_1_326) ec96553_4398_1_218 (ec96553_4398_1_710 g (ec96553_4398_1_503 g) ec96553_4398_1_326 (nat_lit 64) (ec96553_4398_1_705 g ec96553_4398_1_49 (ec96553_4398_1_503 g) (ec96553_4398_1_559 g) (ec96553_4398_1_706 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_4398_1_704 g) ec96553_4398_1_133 ec96553_4398_1_218 (ec96553_4398_1_710 g ec96553_4398_1_83 ec96553_4398_1_197 (nat_lit 2253) (ec96553_4398_1_705 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9524)) (ec96553_4398_1_854 g)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec96553_4398_1_950 g)

theorem ec96553_4398_1_954 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_733 g) (Nat.add ec96553_4398_1_333 ec96553_4398_1_264) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_4398_1_733 g) (ec96553_4398_1_516 g) ec96553_4398_1_186 ec96553_4398_1_333 ec96553_4398_1_264 (ec96553_4398_1_739 g (ec96553_4398_1_503 g) ec96553_4398_1_320 (nat_lit 64) (ec96553_4398_1_738 g ec96553_4398_1_49 (ec96553_4398_1_503 g) (ec96553_4398_1_638 g) (ec96553_4398_1_735 g))) (ec96553_4398_1_739 g ec96553_4398_1_83 ec96553_4398_1_158 (nat_lit 2253) (ec96553_4398_1_738 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9524)) (ec96553_4398_1_862 g))) (ec96553_4398_1_952 g)

theorem ec96553_4398_1_955 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_733 g) ec96553_4398_1_463 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_733 g) (Nat.add ec96553_4398_1_444 ec96553_4398_1_463) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_733 g) ec96553_4398_1_444 ec96553_4398_1_463 Bool.false Bool.false (ec96553_4398_1_954 g)

theorem ec96553_4398_1_956 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_733 g) (Nat.add ec96553_4398_1_444 ec96553_4398_1_463) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_955 g (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_733 g) ec96553_4398_1_425 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_4398_1_733 g) (ec96553_4398_1_561 g) (ec96553_4398_1_503 g) ec96553_4398_1_243 ec96553_4398_1_326 (ec96553_4398_1_738 g ec96553_4398_1_10 (ec96553_4398_1_561 g) ec96553_4398_1_256 (ec96553_4398_1_833 g)) (ec96553_4398_1_737 g ec96553_4398_1_49 (ec96553_4398_1_503 g) (ec96553_4398_1_638 g) (ec96553_4398_1_735 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec96553_4398_1_555 g) (ec96553_4398_1_487 g) (ec96553_4398_1_749 g))))

theorem ec96553_4398_1_958 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec96553_4398_1_574 g) ec96553_4398_1_186 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_183 (ec96553_4398_1_715 g) (Nat.add ec96553_4398_1_444 ec96553_4398_1_463) (ec96553_4398_1_574 g) ec96553_4398_1_186 ec96553_4398_1_310 ec96553_4398_1_218 (ec96553_4398_1_740 g (ec96553_4398_1_561 g) ec96553_4398_1_265 (nat_lit 64) (ec96553_4398_1_737 g ec96553_4398_1_10 (ec96553_4398_1_561 g) ec96553_4398_1_256 (ec96553_4398_1_833 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_4398_1_733 g) ec96553_4398_1_133 ec96553_4398_1_218 (ec96553_4398_1_740 g ec96553_4398_1_83 ec96553_4398_1_197 (nat_lit 2253) (ec96553_4398_1_737 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9524)) (ec96553_4398_1_862 g)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec96553_4398_1_956 g)

theorem ec96553_4398_1_959 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_790 g) (Nat.add ec96553_4398_1_376 ec96553_4398_1_311) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_795 g (ec96553_4398_1_574 g) ec96553_4398_1_186 ec96553_4398_1_376 ec96553_4398_1_311 (ec96553_4398_1_794 g (ec96553_4398_1_561 g) ec96553_4398_1_340 (nat_lit 64) (ec96553_4398_1_787 g ec96553_4398_1_58 (ec96553_4398_1_561 g) (ec96553_4398_1_701 g) (ec96553_4398_1_860 g))) (ec96553_4398_1_794 g ec96553_4398_1_83 ec96553_4398_1_276 (nat_lit 2253) (ec96553_4398_1_881 g)) (ec96553_4398_1_958 g)

theorem ec96553_4398_1_960 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_790 g) ec96553_4398_1_693 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_790 g) (Nat.add ec96553_4398_1_484 ec96553_4398_1_693) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_797 g ec96553_4398_1_484 ec96553_4398_1_693 Bool.false Bool.false (ec96553_4398_1_959 g)

theorem ec96553_4398_1_961 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_790 g) (Nat.add ec96553_4398_1_484 ec96553_4398_1_693) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_960 g (ec96553_4398_1_904 g)

theorem ec96553_4398_1_962 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LE.le.{0} Real Real.instLE (ec96553_4398_1_668 g) ec96553_4398_1_173 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 10036) ec96553_4398_1_200 (ec96553_4398_1_775 g) (Nat.add ec96553_4398_1_484 ec96553_4398_1_693) (ec96553_4398_1_668 g) ec96553_4398_1_173 (Nat.mul (nat_lit 64) ec96553_4398_1_306) ec96553_4398_1_308 (ec96553_4398_1_793 g (ec96553_4398_1_649 g) ec96553_4398_1_306 (nat_lit 64) (ec96553_4398_1_789 g ec96553_4398_1_4 (ec96553_4398_1_649 g) ec96553_4398_1_236 (ec96553_4398_1_871 g))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec96553_4398_1_790 g) ec96553_4398_1_142 ec96553_4398_1_308 (ec96553_4398_1_793 g ec96553_4398_1_83 ec96553_4398_1_244 (nat_lit 2317) (ec96553_4398_1_789 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 10036)) (ec96553_4398_1_878 g)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec96553_4398_1_961 g)

theorem ec96553_4398_1_963 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_760 g) (Nat.add ec96553_4398_1_384 ec96553_4398_1_323) Bool.false :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_766 g (ec96553_4398_1_668 g) ec96553_4398_1_173 ec96553_4398_1_384 ec96553_4398_1_323 (ec96553_4398_1_762 g (ec96553_4398_1_649 g) ec96553_4398_1_363 (nat_lit 64) (ec96553_4398_1_761 g ec96553_4398_1_102 (ec96553_4398_1_649 g) ec96553_4398_1_590 (ec96553_4398_1_759 g))) (ec96553_4398_1_762 g ec96553_4398_1_83 ec96553_4398_1_270 (nat_lit 2317) (ec96553_4398_1_761 g (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 18996)) (ec96553_4398_1_870 g))) (ec96553_4398_1_962 g)

theorem ec96553_4398_1_964 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_760 g) ec96553_4398_1_480 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_760 g) (Nat.add ec96553_4398_1_512 ec96553_4398_1_480) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_765 g ec96553_4398_1_512 ec96553_4398_1_480 Bool.false Bool.false (ec96553_4398_1_963 g)

theorem ec96553_4398_1_965 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_760 g) (Nat.add ec96553_4398_1_512 ec96553_4398_1_480) (Bool.or Bool.false Bool.false) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_964 g (ec96553_4398_1_763 g ec96553_4398_1_442 Bool.false (nat_lit 2303) (ec96553_4398_1_766 g ec96553_4398_1_401 ec96553_4398_1_83 ec96553_4398_1_351 ec96553_4398_1_239 (ec96553_4398_1_761 g ec96553_4398_1_67 ec96553_4398_1_401 ec96553_4398_1_417 (ec96553_4398_1_856 g)) (ec96553_4398_1_875 g) ec96553_4398_1_634))

theorem ec96553_4398_1_966 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_760 g) ec96553_4398_1_515 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_760 g) (Nat.add ec96553_4398_1_639 ec96553_4398_1_515) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_765 g ec96553_4398_1_639 ec96553_4398_1_515 Bool.false Bool.true (ec96553_4398_1_965 g)

theorem ec96553_4398_1_967 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_760 g) (Nat.add ec96553_4398_1_639 ec96553_4398_1_515) (Bool.or Bool.false Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec96553_4398_1_966 g (ec96553_4398_1_765 g ec96553_4398_1_378 ec96553_4398_1_359 Bool.false Bool.true (ec96553_4398_1_763 g ec96553_4398_1_350 Bool.false (nat_lit 63) (ec96553_4398_1_766 g OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_4398_1_145 (nat_lit 0) ec96553_4398_1_303 (ec96553_4398_1_764 g) (ec96553_4398_1_758 g ec96553_4398_1_19 ec96553_4398_1_145 ec96553_4398_1_248 (ec96553_4398_1_867 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec96553_4398_1_145 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec96553_4398_1_763 g ec96553_4398_1_305 Bool.true (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_4398_1_760 g) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_4398_1_83 (nat_lit 0) ec96553_4398_1_239 (ec96553_4398_1_764 g) (ec96553_4398_1_875 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

theorem ec96553_4398_1_968 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec96553_4398_1_712 g) ec96553_4398_1_145 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 18996) ec96553_4398_1_176 (ec96553_4398_1_754 g) (Nat.add ec96553_4398_1_639 ec96553_4398_1_515) (ec96553_4398_1_712 g) ec96553_4398_1_145 (Nat.add ec96553_4398_1_370 ec96553_4398_1_372) (ec96553_4398_1_209 ec96553_4398_1_19) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_4398_1_760 g) (ec96553_4398_1_649 g) ec96553_4398_1_411 ec96553_4398_1_370 ec96553_4398_1_372 (ec96553_4398_1_758 g ec96553_4398_1_102 (ec96553_4398_1_649 g) ec96553_4398_1_590 (ec96553_4398_1_759 g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_760 g) ec96553_4398_1_401 ec96553_4398_1_336 (nat_lit 36) (ec96553_4398_1_758 g ec96553_4398_1_67 ec96553_4398_1_401 ec96553_4398_1_417 (ec96553_4398_1_856 g)))) (ec96553_4398_1_761 g ec96553_4398_1_19 ec96553_4398_1_145 ec96553_4398_1_248 (ec96553_4398_1_867 g)) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec96553_4398_1_967 g)

theorem ec96553_4398_1_969 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec96553_4398_1_83 (ec96553_4398_1_652 g) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec96553_4398_1_83 (ec96553_4398_1_652 g)) ec96553_4398_1_145 (ec96553_4398_1_712 g) (ec96553_4398_1_53 (nat_lit 36) ec96553_4398_1_83 (ec96553_4398_1_648 g) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec96553_4398_1_968 g)

theorem ec96553_4398_1_970 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @LT.lt.{0} Real Real.instLT (ec96553_4398_1_652 g) ec96553_4398_1_83 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec96553_4398_1_83 (ec96553_4398_1_652 g) (ec96553_4398_1_969 g)

theorem ec96553_4398_1_971 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_722 g a) (Nat.add ec96553_4398_1_345 ec96553_4398_1_168) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_725 g a (ec96553_4398_1_652 g) ec96553_4398_1_83 ec96553_4398_1_345 ec96553_4398_1_168 (ec96553_4398_1_726 g a (ec96553_4398_1_648 g) ec96553_4398_1_302 (nat_lit 68719476736) (ec96553_4398_1_719 g a ec96553_4398_1_71 (ec96553_4398_1_648 g) (ec96553_4398_1_391 g a) (ec96553_4398_1_718 g a))) (ec96553_4398_1_864 g a) (ec96553_4398_1_970 g)

theorem ec96553_4398_1_972 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_722 g a) (Nat.mul (Nat.succ (nat_lit 68719476735)) ec96553_4398_1_423) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_727 g a ec96553_4398_1_423 Bool.true (nat_lit 68719476735) (ec96553_4398_1_971 g a)

theorem ec96553_4398_1_973 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_722 g a) ec96553_4398_1_552 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_722 g a) (Nat.add ec96553_4398_1_464 ec96553_4398_1_552) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_724 g a ec96553_4398_1_464 ec96553_4398_1_552 Bool.true Bool.true (ec96553_4398_1_972 g a)

theorem ec96553_4398_1_974 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_808 g a) (Nat.add ec96553_4398_1_379 ec96553_4398_1_238) Bool.true :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_814 g a (ec96553_4398_1_652 g) ec96553_4398_1_83 ec96553_4398_1_379 ec96553_4398_1_238 (ec96553_4398_1_816 g a (ec96553_4398_1_648 g) ec96553_4398_1_366 (nat_lit 68719476736) (ec96553_4398_1_810 g a ec96553_4398_1_99 (ec96553_4398_1_648 g) (ec96553_4398_1_717 g a) (ec96553_4398_1_812 g a))) (ec96553_4398_1_882 g a) (ec96553_4398_1_970 g)

theorem ec96553_4398_1_975 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_808 g a) ec96553_4398_1_692 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec96553_4398_1_808 g a) (Nat.add ec96553_4398_1_492 ec96553_4398_1_692) (Bool.or Bool.true Bool.true) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_813 g a ec96553_4398_1_492 ec96553_4398_1_692 Bool.true Bool.true (ec96553_4398_1_974 g a)

theorem ec96553_4398_1_1031 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_677 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec96553_4398_1_1001 g a)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_677 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_4398_1_1001 g a) (ec96553_4398_1_1030 g a h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_4398_1_394 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_4398_1_886 g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_big g))

theorem ec96553_4398_1_1033 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_677 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) → @LT.lt.{0} Real Real.instLT ec96553_4398_1_144 (ec96553_4398_1_993 g a) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_677 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5070602400912917606811446542336) ec96553_4398_1_184 (ec96553_4398_1_805 g a) (Nat.add ec96553_4398_1_492 ec96553_4398_1_692) ec96553_4398_1_144 (ec96553_4398_1_993 g a) (Nat.mul (nat_lit 1267650600228229401496703205375) ec96553_4398_1_238) (Nat.mul (nat_lit 68719476736) ec96553_4398_1_291) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_998 g a) ec96553_4398_1_83 ec96553_4398_1_238 (nat_lit 1267650600228229401496703205375) (ec96553_4398_1_882 g a)) (ec96553_4398_1_989 g a (ec96553_4398_1_982 g a) ec96553_4398_1_291 (nat_lit 68719476736) (ec96553_4398_1_1012 g a ec96553_4398_1_9 (ec96553_4398_1_982 g a) ec96553_4398_1_273 (ec96553_4398_1_995 g a))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec96553_4398_1_975 g a (ec96553_4398_1_813 g a ec96553_4398_1_498 ec96553_4398_1_581 Bool.true Bool.false (ec96553_4398_1_1005 g a ec96553_4398_1_470 Bool.true (nat_lit 68719476735) (ec96553_4398_1_814 g a ec96553_4398_1_131 (ec96553_4398_1_1001 g a) ec96553_4398_1_312 ec96553_4398_1_357 (ec96553_4398_1_989 g a ec96553_4398_1_83 ec96553_4398_1_220 (nat_lit 18446744073709551616) (ec96553_4398_1_1012 g a (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5070602400912917606811446542336)) (ec96553_4398_1_879 g a))) (ec96553_4398_1_985 g a ec96553_4398_1_51 (ec96553_4398_1_1001 g a) (ec96553_4398_1_1008 g a) (ec96553_4398_1_1011 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec96553_4398_1_1001 g a) ec96553_4398_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec96553_4398_1_1001 g a) ec96553_4398_1_131) (ec96553_4398_1_979 g a) ec96553_4398_1_494 (ec96553_4398_1_53 (nat_lit 64) (ec96553_4398_1_1001 g a) ec96553_4398_1_83 (ec96553_4398_1_1032 g a h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 216724) ec96553_4398_1_163 (ec96553_4398_1_756 g a) (Nat.add ec96553_4398_1_580 ec96553_4398_1_582) ec96553_4398_1_494 (ec96553_4398_1_979 g a) (Nat.add ec96553_4398_1_304 ec96553_4398_1_375) (ec96553_4398_1_212 ec96553_4398_1_114) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_4398_1_1015 g a) ec96553_4398_1_145 ec96553_4398_1_409 ec96553_4398_1_304 ec96553_4398_1_375 (ec96553_4398_1_1018 g a ec96553_4398_1_18 ec96553_4398_1_145 ec96553_4398_1_217 (ec96553_4398_1_1016 g a)) (ec96553_4398_1_1010 g a ec96553_4398_1_401 ec96553_4398_1_341 (nat_lit 64) (ec96553_4398_1_1018 g a ec96553_4398_1_45 ec96553_4398_1_401 ec96553_4398_1_419 (ec96553_4398_1_1013 g a)))) (ec96553_4398_1_1026 g a ec96553_4398_1_114 (ec96553_4398_1_979 g a) ec96553_4398_1_587 (ec96553_4398_1_1004 g a)) (nat_lit 15) (@Eq.refl.{1} Bool Bool.true) (ec96553_4398_1_1007 g a ec96553_4398_1_580 ec96553_4398_1_582 Bool.false Bool.true (ec96553_4398_1_1007 g a ec96553_4398_1_377 ec96553_4398_1_478 Bool.false Bool.false (ec96553_4398_1_977 g a ec96553_4398_1_343 Bool.false (nat_lit 15) (ec96553_4398_1_987 g a ec96553_4398_1_145 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_4398_1_292 (nat_lit 0) (ec96553_4398_1_1026 g a ec96553_4398_1_18 ec96553_4398_1_145 ec96553_4398_1_217 (ec96553_4398_1_1016 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec96553_4398_1_1015 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec96553_4398_1_145 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))) (ec96553_4398_1_977 g a ec96553_4398_1_441 Bool.false (nat_lit 1023) (ec96553_4398_1_987 g a ec96553_4398_1_401 ec96553_4398_1_83 ec96553_4398_1_344 ec96553_4398_1_229 (ec96553_4398_1_1026 g a ec96553_4398_1_45 ec96553_4398_1_401 ec96553_4398_1_419 (ec96553_4398_1_1013 g a)) (ec96553_4398_1_1014 g a) ec96553_4398_1_634))) (ec96553_4398_1_1007 g a ec96553_4398_1_509 ec96553_4398_1_360 Bool.true Bool.true (ec96553_4398_1_997 g a ec96553_4398_1_120 (ec96553_4398_1_994 g a) ec96553_4398_1_329 ec96553_4398_1_392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_1015 g a) ec96553_4398_1_83 ec96553_4398_1_234 (nat_lit 53125) (ec96553_4398_1_1026 g a (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 216724)) (ec96553_4398_1_873 g a))) (ec96553_4398_1_1010 g a (ec96553_4398_1_979 g a) ec96553_4398_1_369 (nat_lit 16) (ec96553_4398_1_1018 g a ec96553_4398_1_114 (ec96553_4398_1_979 g a) ec96553_4398_1_587 (ec96553_4398_1_1004 g a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 212628) ec96553_4398_1_94 (ec96553_4398_1_731 g a) (Nat.add ec96553_4398_1_428 ec96553_4398_1_461) ec96553_4398_1_120 (ec96553_4398_1_994 g a) ec96553_4398_1_241 (Nat.mul (nat_lit 16) ec96553_4398_1_318) (ec96553_4398_1_746 g a ec96553_4398_1_83 ec96553_4398_1_178 (nat_lit 53125) (ec96553_4398_1_1024 g a (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212628)) (ec96553_4398_1_859 g a))) (ec96553_4398_1_748 g a (ec96553_4398_1_979 g a) ec96553_4398_1_318 (nat_lit 16) (ec96553_4398_1_978 g a ec96553_4398_1_55 (ec96553_4398_1_979 g a) (ec96553_4398_1_396 g) (ec96553_4398_1_1025 g a))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec96553_4398_1_945 g a (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_1002 g a) ec96553_4398_1_424 Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec96553_4398_1_1002 g a) (ec96553_4398_1_31 g) (ec96553_4398_1_979 g a) ec96553_4398_1_269 ec96553_4398_1_286 (ec96553_4398_1_978 g a ec96553_4398_1_29 (ec96553_4398_1_31 g) ec96553_4398_1_275 (ec96553_4398_1_837 g a)) (ec96553_4398_1_1024 g a ec96553_4398_1_55 (ec96553_4398_1_979 g a) (ec96553_4398_1_396 g) (ec96553_4398_1_1025 g a)) (ec96553_4398_1_1031 g a h)))))) (ec96553_4398_1_977 g a ec96553_4398_1_321 Bool.true (nat_lit 52100) (ec96553_4398_1_997 g a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_4398_1_83 (nat_lit 0) ec96553_4398_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_4398_1_1015 g a)) (ec96553_4398_1_1014 g a) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))) (ec96553_4398_1_1005 g a ec96553_4398_1_562 Bool.false (nat_lit 68719476735) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_4398_1_998 g a) (ec96553_4398_1_1001 g a) (ec96553_4398_1_990 g a) ec96553_4398_1_353 ec96553_4398_1_489 (ec96553_4398_1_1012 g a ec96553_4398_1_51 (ec96553_4398_1_1001 g a) (ec96553_4398_1_1008 g a) (ec96553_4398_1_1011 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_4398_1_998 g a) (ec96553_4398_1_982 g a) (ec96553_4398_1_648 g) ec96553_4398_1_285 ec96553_4398_1_373 (ec96553_4398_1_985 g a ec96553_4398_1_9 (ec96553_4398_1_982 g a) ec96553_4398_1_273 (ec96553_4398_1_995 g a)) (ec96553_4398_1_985 g a ec96553_4398_1_99 (ec96553_4398_1_648 g) (ec96553_4398_1_717 g a) (ec96553_4398_1_812 g a))) (ec96553_4398_1_1028 g a)))))

theorem ec96553_4398_1_1034 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_677 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) → False :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) (h : Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_677 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 4584560) ec96553_4398_1_426 (ec96553_4398_1_840 g a) (Nat.add ec96553_4398_1_855 ec96553_4398_1_869) (ec96553_4398_1_1020 g a ec96553_4398_1_855 ec96553_4398_1_869 Bool.true Bool.true (ec96553_4398_1_1020 g a ec96553_4398_1_799 ec96553_4398_1_823 Bool.true Bool.false (ec96553_4398_1_1020 g a ec96553_4398_1_675 ec96553_4398_1_707 Bool.false Bool.true (ec96553_4398_1_991 g a ec96553_4398_1_670 Bool.false (nat_lit 127) (ec96553_4398_1_850 g a (ec96553_4398_1_983 g a) (ec96553_4398_1_40 g) ec96553_4398_1_500 ec96553_4398_1_550 (ec96553_4398_1_843 g a ec96553_4398_1_100 (ec96553_4398_1_983 g a) ec96553_4398_1_572 (ec96553_4398_1_895 g a)) (ec96553_4398_1_890 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec96553_4398_1_982 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.C g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.rate_le g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5070602400912917606261690728444) ec96553_4398_1_70 (ec96553_4398_1_385 g a) (Nat.add ec96553_4398_1_404 ec96553_4398_1_280) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec96553_4398_1_982 g a) (nat_lit 0) (ec96553_4398_1_76 ec96553_4398_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec96553_4398_1_986 g a)) (ec96553_4398_1_1023 g a ec96553_4398_1_11 (ec96553_4398_1_982 g a) ec96553_4398_1_231 (ec96553_4398_1_999 g a)) (nat_lit 68719476735) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_986 g a) ec96553_4398_1_404 ec96553_4398_1_280 Bool.true Bool.true (ec96553_4398_1_980 g a ec96553_4398_1_144 (ec96553_4398_1_993 g a) ec96553_4398_1_182 ec96553_4398_1_247 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_986 g a) ec96553_4398_1_83 ec96553_4398_1_111 (nat_lit 1267650600228229401496703205375) (ec96553_4398_1_1023 g a (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5070602400912917606261690728444)) (ec96553_4398_1_1022 g a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_986 g a) (ec96553_4398_1_982 g a) ec96553_4398_1_177 (nat_lit 68719476736) (ec96553_4398_1_981 g a ec96553_4398_1_11 (ec96553_4398_1_982 g a) ec96553_4398_1_231 (ec96553_4398_1_999 g a))) (ec96553_4398_1_1033 g a h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec96553_4398_1_986 g a) ec96553_4398_1_188 Bool.true (nat_lit 1267650600228229401496703205374) (ec96553_4398_1_980 g a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_4398_1_83 (nat_lit 0) ec96553_4398_1_107 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_4398_1_986 g a)) (ec96553_4398_1_981 g a (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5070602400912917606261690728444)) (ec96553_4398_1_1022 g a)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))) (ec96553_4398_1_941 g a)) (ec96553_4398_1_957 g a)) (ec96553_4398_1_953 g a (ec96553_4398_1_946 g a (ec96553_4398_1_1020 g a ec96553_4398_1_674 ec96553_4398_1_732 Bool.true Bool.false (ec96553_4398_1_991 g a ec96553_4398_1_669 Bool.true (nat_lit 127) (ec96553_4398_1_901 g a (ec96553_4398_1_1031 g a h))) (ec96553_4398_1_991 g a ec96553_4398_1_723 Bool.false (nat_lit 127) (ec96553_4398_1_934 g a (ec96553_4398_1_53 (nat_lit 1) (ec96553_4398_1_1001 g a) (ec96553_4398_1_982 g a) (ec96553_4398_1_1032 g a h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec96553_4398_1_109 (ec96553_4398_1_798 g a) (Nat.add ec96553_4398_1_517 ec96553_4398_1_414) (ec96553_4398_1_1001 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec96553_4398_1_982 g a)) (ec96553_4398_1_137 ec96553_4398_1_12) (Nat.mul (nat_lit 2) ec96553_4398_1_165) (ec96553_4398_1_1017 g a ec96553_4398_1_12 (ec96553_4398_1_1001 g a) (ec96553_4398_1_1009 g a) (ec96553_4398_1_992 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec96553_4398_1_996 g a) (ec96553_4398_1_982 g a) ec96553_4398_1_165 (nat_lit 2) (ec96553_4398_1_1000 g a (nat_lit 1) (ec96553_4398_1_982 g a) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec96553_4398_1_872 g a))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec96553_4398_1_996 g a) ec96553_4398_1_517 ec96553_4398_1_414 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec96553_4398_1_996 g a) (ec96553_4398_1_1001 g a) (ec96553_4398_1_990 g a) ec96553_4398_1_246 ec96553_4398_1_408 (ec96553_4398_1_1000 g a ec96553_4398_1_12 (ec96553_4398_1_1001 g a) (ec96553_4398_1_1009 g a) (ec96553_4398_1_992 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec96553_4398_1_996 g a) (ec96553_4398_1_982 g a) (ec96553_4398_1_648 g) ec96553_4398_1_193 ec96553_4398_1_324 (ec96553_4398_1_988 g a) (ec96553_4398_1_1017 g a ec96553_4398_1_59 (ec96553_4398_1_648 g) (ec96553_4398_1_1019 g a) (ec96553_4398_1_1003 g a))) (ec96553_4398_1_1028 g a)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec96553_4398_1_996 g a) (ec96553_4398_1_648 g) (ec96553_4398_1_982 g a) ec96553_4398_1_315 ec96553_4398_1_193 (ec96553_4398_1_1000 g a ec96553_4398_1_59 (ec96553_4398_1_648 g) (ec96553_4398_1_1019 g a) (ec96553_4398_1_1003 g a)) (ec96553_4398_1_988 g a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 348449143727040986624274529872812932333568) ec96553_4398_1_90 (ec96553_4398_1_711 g a) (Nat.add ec96553_4398_1_464 ec96553_4398_1_552) (ec96553_4398_1_648 g) (ec96553_4398_1_982 g a) (ec96553_4398_1_115 ec96553_4398_1_71) (ec96553_4398_1_116 ec96553_4398_1_14) (ec96553_4398_1_1029 g a ec96553_4398_1_71 (ec96553_4398_1_648 g) (ec96553_4398_1_391 g a) (ec96553_4398_1_718 g a)) (ec96553_4398_1_984 g a ec96553_4398_1_14 (ec96553_4398_1_982 g a) ec96553_4398_1_225 (ec96553_4398_1_976 g a)) (nat_lit 4722366482869645213695) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec96553_4398_1_973 g a (ec96553_4398_1_724 g a ec96553_4398_1_462 ec96553_4398_1_331 Bool.true Bool.true (ec96553_4398_1_1006 g a ec96553_4398_1_421 Bool.true (nat_lit 68719476735) (ec96553_4398_1_1021 g a ec96553_4398_1_144 (ec96553_4398_1_993 g a) ec96553_4398_1_261 ec96553_4398_1_307 (ec96553_4398_1_726 g a ec96553_4398_1_83 ec96553_4398_1_156 (nat_lit 1267650600228229401496703205375) (ec96553_4398_1_984 g a (nat_lit 1) ec96553_4398_1_83 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 348449143727040986624274529872812932333568)) (ec96553_4398_1_857 g a))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec96553_4398_1_1027 g a) (ec96553_4398_1_982 g a) ec96553_4398_1_240 (nat_lit 68719476736) (ec96553_4398_1_1029 g a ec96553_4398_1_14 (ec96553_4398_1_982 g a) ec96553_4398_1_225 (ec96553_4398_1_976 g a))) (ec96553_4398_1_1033 g a h))) (ec96553_4398_1_1006 g a ec96553_4398_1_224 Bool.true (nat_lit 87112285931760246646623899502395223179263) (ec96553_4398_1_1021 g a OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec96553_4398_1_83 (nat_lit 0) ec96553_4398_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec96553_4398_1_1027 g a)) (ec96553_4398_1_864 g a) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))))))))) (@Eq.refl.{1} Bool Bool.true)

theorem ec96553_4398_1_1035 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_677 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @Classical.byContradiction (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_677 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (ec96553_4398_1_1034 g a)

theorem ec96553_4398_1_1036 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_4398_1_544 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ @ec96553_4398_1_50 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (ec96553_4398_1_544 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec96553_4398_1_48 (ec96553_4398_1_1035 g a)

theorem ec96553_4398_1_1037 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_4398_1_544 g a) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (a : Bool) ↦ ec96553_4398_1_1036 g a (@LT.lt.le.{0} Real Real.instPreorder ec96553_4398_1_87 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K_pos g))

theorem ec96553_4398_1_1038 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec96553_4398_1_32 T) → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_4398_1_577 g a) (ec96553_4398_1_32 T)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_4398_1_374 g) (ec96553_4398_1_32 T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (a : Bool) ↦ @ec96553_4398_1_50 (ec96553_4398_1_32 T) (ec96553_4398_1_577 g a) (ec96553_4398_1_374 g) ec96553_4398_1_48 (ec96553_4398_1_1037 g a)

theorem ec96553_4398_1_1039 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_4398_1_577 g a) (ec96553_4398_1_32 T)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec96553_4398_1_374 g) (ec96553_4398_1_32 T)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ ec96553_4398_1_1038 g T a (@le_of_lt.{0} Real ec96553_4398_1_27 ec96553_4398_1_87 (ec96553_4398_1_32 T) (@Iff.mpr (@LT.lt.{0} Real (@Preorder.toLT.{0} Real ec96553_4398_1_27) (ec96553_4398_1_6 (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec96553_4398_1_56)))))) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec96553_4398_1_56) T)) (@LT.lt.{0} Nat instLTNat ec96553_4398_1_41 T) (@Nat.cast_pos'.{0} Real ec96553_4398_1_56 Real.partialOrder (@IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) Real.instZeroLEOneClass (@NeZero.charZero_one.{0} Real ec96553_4398_1_56 (@FloorSemiring.instCharZero.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing))) T) hT))

theorem ec96553_4398_1_1040 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat), @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T → ∀ (a : Bool), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_632 g T a) (ec96553_4398_1_476 g T) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) (T : Nat) (hT : @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) T) (a : Bool) ↦ @Eq.mpr.{0} (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_632 g T a) (ec96553_4398_1_476 g T)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_632 g T a) (ec96553_4398_1_101 (ec96553_4398_1_374 g) (ec96553_4398_1_32 T))) (@id.{0} (@Eq.{1} Prop (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_632 g T a) (ec96553_4398_1_476 g T)) (@LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_632 g T a) (ec96553_4398_1_101 (ec96553_4398_1_374 g) (ec96553_4398_1_32 T)))) (@congrArg.{1, 1} Real Prop (ec96553_4398_1_383 g) (ec96553_4398_1_374 g) (fun (_a : Real) ↦ @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (ec96553_4398_1_632 g T a) (ec96553_4398_1_101 _a (ec96553_4398_1_32 T))) (@sq.{0} Real Real.instMonoid (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g)))) (ec96553_4398_1_1039 g T hT a)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma L_bound (hT : 0 < T) (a : Bool) :
    (g.plan.L T (g.depth T) a : ℝ) ≤ g.K ^ 2 * T := by
  exact (@LE.le.trans Real Real.instPreorder (ec96553_4398_1_22 (@OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction.Plan.L (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.σ g) Bool (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.plan g) T (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.depth g T) a)) (ec96553_4398_1_632 g T a) (ec96553_4398_1_476 g T) (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.L_le g T hT a) (ec96553_4398_1_1040 g T hT a))

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ProbeBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

variable (g : JetAgreement)

variable (T : ℕ)

@[reducible] noncomputable def ec24948_3334_1_402 :
    Nat :=
  Nat.mul (nat_lit 159873) ec24948_3334_1_339

@[reducible] noncomputable def ec24948_3334_1_477 :
    Nat :=
  Nat.mul (nat_lit 6400) ec24948_3334_1_430

@[reducible] noncomputable def ec24948_3334_1_623 :
    Nat :=
  Nat.add ec24948_3334_1_477 ec24948_3334_1_409

@[reducible] noncomputable def ec24948_3334_1_656 :
    Nat :=
  ec24948_3334_1_7 ec24948_3334_1_623

@[reducible] noncomputable def ec24948_3334_1_765 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_758

@[reducible] noncomputable def ec24948_3334_1_771 :
    Nat :=
  ec24948_3334_1_765 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_773 :
    Nat :=
  ec24948_3334_1_763 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_779 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_770

@[reducible] noncomputable def ec24948_3334_1_781 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_770

@[reducible] noncomputable def ec24948_3334_1_782 :
    Nat :=
  ec24948_3334_1_779 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_783 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_24

@[reducible] noncomputable def ec24948_3334_1_784 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_24

@[reducible] noncomputable def ec24948_3334_1_785 :
    Nat :=
  Nat.mul (nat_lit 70) ec24948_3334_1_771

@[reducible] noncomputable def ec24948_3334_1_786 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_3334_1_771

@[reducible] noncomputable def ec24948_3334_1_787 :
    Nat :=
  ec24948_3334_1_781 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_789 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec24948_3334_1_773

@[reducible] noncomputable def ec24948_3334_1_790 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec24948_3334_1_771

@[reducible] noncomputable def ec24948_3334_1_796 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_3334_1_782

@[reducible] noncomputable def ec24948_3334_1_797 :
    Nat :=
  Nat.mul (nat_lit 70) ec24948_3334_1_782

@[reducible] noncomputable def ec24948_3334_1_798 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec24948_3334_1_782

@[reducible] noncomputable def ec24948_3334_1_799 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_117

@[reducible] noncomputable def ec24948_3334_1_800 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_55

@[reducible] noncomputable def ec24948_3334_1_802 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_117

@[reducible] noncomputable def ec24948_3334_1_803 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_55

@[reducible] noncomputable def ec24948_3334_1_804 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec24948_3334_1_787

@[reducible] noncomputable def ec24948_3334_1_811 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399999249944130559)) ec24948_3334_1_786

@[reducible] noncomputable def ec24948_3334_1_813 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_3334_1_799

@[reducible] noncomputable def ec24948_3334_1_814 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_181

@[reducible] noncomputable def ec24948_3334_1_815 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_121

@[reducible] noncomputable def ec24948_3334_1_817 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_181

@[reducible] noncomputable def ec24948_3334_1_818 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_121

@[reducible] noncomputable def ec24948_3334_1_823 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399999499944130559)) ec24948_3334_1_796

@[reducible] noncomputable def ec24948_3334_1_827 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_3334_1_815

@[reducible] noncomputable def ec24948_3334_1_831 :
    Nat :=
  Nat.mul (nat_lit 65536) ec24948_3334_1_817

@[reducible] noncomputable def ec24948_3334_1_833 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_161

@[reducible] noncomputable def ec24948_3334_1_840 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_225

@[reducible] noncomputable def ec24948_3334_1_844 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_225

@[reducible] noncomputable def ec24948_3334_1_850 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_161

@[reducible] noncomputable def ec24948_3334_1_862 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_247

@[reducible] noncomputable def ec24948_3334_1_869 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_340

@[reducible] noncomputable def ec24948_3334_1_876 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_247

@[reducible] noncomputable def ec24948_3334_1_879 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_340

@[reducible] noncomputable def ec24948_3334_1_881 :
    Nat :=
  Nat.mul (nat_lit 65536) ec24948_3334_1_850

@[reducible] noncomputable def ec24948_3334_1_890 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_391

@[reducible] noncomputable def ec24948_3334_1_894 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_391

@[reducible] noncomputable def ec24948_3334_1_900 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_347

@[reducible] noncomputable def ec24948_3334_1_903 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_347

@[reducible] noncomputable def ec24948_3334_1_910 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec24948_3334_1_895

@[reducible] noncomputable def ec24948_3334_1_912 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_895

@[reducible] noncomputable def ec24948_3334_1_915 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_444

@[reducible] noncomputable def ec24948_3334_1_916 :
    Nat :=
  ec24948_3334_1_910 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_917 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_378

@[reducible] noncomputable def ec24948_3334_1_918 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_378

@[reducible] noncomputable def ec24948_3334_1_919 :
    Nat :=
  ec24948_3334_1_912 (nat_lit 1)

@[reducible] noncomputable def ec24948_3334_1_921 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_444

@[reducible] noncomputable def ec24948_3334_1_922 :
    Nat :=
  Nat.mul (nat_lit 10000000000) ec24948_3334_1_916

@[reducible] noncomputable def ec24948_3334_1_923 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_472

@[reducible] noncomputable def ec24948_3334_1_925 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_472

@[reducible] noncomputable def ec24948_3334_1_927 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_45

@[reducible] noncomputable def ec24948_3334_1_928 :
    Nat :=
  Nat.mul (nat_lit 70) ec24948_3334_1_919

@[reducible] noncomputable def ec24948_3334_1_929 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_447

@[reducible] noncomputable def ec24948_3334_1_931 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec24948_3334_1_919

@[reducible] noncomputable def ec24948_3334_1_932 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_45

@[reducible] noncomputable def ec24948_3334_1_933 :
    Nat :=
  Nat.add (nat_lit 0) ec24948_3334_1_919

@[reducible] noncomputable def ec24948_3334_1_940 :
    Nat :=
  Nat.mul (nat_lit 1) ec24948_3334_1_932

@[reducible] noncomputable def ec24948_3334_1_941 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_459

@[reducible] noncomputable def ec24948_3334_1_942 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_122

@[reducible] noncomputable def ec24948_3334_1_943 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_499

@[reducible] noncomputable def ec24948_3334_1_945 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_122

@[reducible] noncomputable def ec24948_3334_1_947 :
    Nat :=
  Nat.mul (nat_lit 100) ec24948_3334_1_927

@[reducible] noncomputable def ec24948_3334_1_948 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_499

@[reducible] noncomputable def ec24948_3334_1_949 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_459

@[reducible] noncomputable def ec24948_3334_1_952 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_3334_1_929

theorem ec24948_3334_1_953 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_3334_1_127 (ec24948_3334_1_488 g) ec24948_3334_1_33 ec24948_3334_1_303 :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_166 (ec24948_3334_1_488 g) ec24948_3334_1_33 (OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.K g) ec24948_3334_1_303 (ec24948_3334_1_560 g)

@[reducible] noncomputable def ec24948_3334_1_955 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11258999061553712487947976048634)) ec24948_3334_1_933

@[reducible] noncomputable def ec24948_3334_1_958 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_525

@[reducible] noncomputable def ec24948_3334_1_960 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_191

@[reducible] noncomputable def ec24948_3334_1_961 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_506

@[reducible] noncomputable def ec24948_3334_1_965 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_191

@[reducible] noncomputable def ec24948_3334_1_967 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_506

@[reducible] noncomputable def ec24948_3334_1_968 :
    Nat :=
  Nat.mul (nat_lit 100000) ec24948_3334_1_943

@[reducible] noncomputable def ec24948_3334_1_970 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_525

@[reducible] noncomputable def ec24948_3334_1_978 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_250

@[reducible] noncomputable def ec24948_3334_1_979 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_543

@[reducible] noncomputable def ec24948_3334_1_981 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_524

@[reducible] noncomputable def ec24948_3334_1_982 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_543

@[reducible] noncomputable def ec24948_3334_1_983 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_250

@[reducible] noncomputable def ec24948_3334_1_984 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_524

@[reducible] noncomputable def ec24948_3334_1_997 :
    Nat :=
  Nat.mul (nat_lit 100000) ec24948_3334_1_981

@[reducible] noncomputable def ec24948_3334_1_998 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_344

@[reducible] noncomputable def ec24948_3334_1_1000 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_539

@[reducible] noncomputable def ec24948_3334_1_1001 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_539

@[reducible] noncomputable def ec24948_3334_1_1003 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_344

@[reducible] noncomputable def ec24948_3334_1_1005 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_571

@[reducible] noncomputable def ec24948_3334_1_1011 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_571

@[reducible] noncomputable def ec24948_3334_1_1018 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_579

@[reducible] noncomputable def ec24948_3334_1_1020 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_385

@[reducible] noncomputable def ec24948_3334_1_1022 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_562

@[reducible] noncomputable def ec24948_3334_1_1023 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_385

@[reducible] noncomputable def ec24948_3334_1_1025 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_562

@[reducible] noncomputable def ec24948_3334_1_1040 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_443

@[reducible] noncomputable def ec24948_3334_1_1041 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_577

@[reducible] noncomputable def ec24948_3334_1_1046 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_577

@[reducible] noncomputable def ec24948_3334_1_1047 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_443

@[reducible] noncomputable def ec24948_3334_1_1048 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_600

@[reducible] noncomputable def ec24948_3334_1_1049 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_600

@[reducible] noncomputable def ec24948_3334_1_1052 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_619

@[reducible] noncomputable def ec24948_3334_1_1053 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_473

@[reducible] noncomputable def ec24948_3334_1_1054 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_598

@[reducible] noncomputable def ec24948_3334_1_1055 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_473

@[reducible] noncomputable def ec24948_3334_1_1057 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_598

@[reducible] noncomputable def ec24948_3334_1_1058 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_619

@[reducible] noncomputable def ec24948_3334_1_1061 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_496

@[reducible] noncomputable def ec24948_3334_1_1062 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_496

@[reducible] noncomputable def ec24948_3334_1_1063 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_616

@[reducible] noncomputable def ec24948_3334_1_1064 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_633

@[reducible] noncomputable def ec24948_3334_1_1065 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_616

@[reducible] noncomputable def ec24948_3334_1_1066 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_633

@[reducible] noncomputable def ec24948_3334_1_1067 :
    Nat :=
  Nat.mul (nat_lit 100000) ec24948_3334_1_1055

@[reducible] noncomputable def ec24948_3334_1_1077 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_666

@[reducible] noncomputable def ec24948_3334_1_1078 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_666

@[reducible] noncomputable def ec24948_3334_1_1079 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_644

@[reducible] noncomputable def ec24948_3334_1_1080 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_644

@[reducible] noncomputable def ec24948_3334_1_1081 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_528

@[reducible] noncomputable def ec24948_3334_1_1082 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_528

@[reducible] noncomputable def ec24948_3334_1_1089 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_662

@[reducible] noncomputable def ec24948_3334_1_1090 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_687

@[reducible] noncomputable def ec24948_3334_1_1091 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_540

@[reducible] noncomputable def ec24948_3334_1_1092 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_540

@[reducible] noncomputable def ec24948_3334_1_1095 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_687

@[reducible] noncomputable def ec24948_3334_1_1096 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_662

@[reducible] noncomputable def ec24948_3334_1_1098 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_553

@[reducible] noncomputable def ec24948_3334_1_1099 :
    Nat :=
  Nat.mul (nat_lit 34359738368) ec24948_3334_1_1092

@[reducible] noncomputable def ec24948_3334_1_1100 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_683

@[reducible] noncomputable def ec24948_3334_1_1102 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_683

@[reducible] noncomputable def ec24948_3334_1_1103 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_697

@[reducible] noncomputable def ec24948_3334_1_1104 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_697

@[reducible] noncomputable def ec24948_3334_1_1105 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_553

@[reducible] noncomputable def ec24948_3334_1_1107 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_694

@[reducible] noncomputable def ec24948_3334_1_1108 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_576

@[reducible] noncomputable def ec24948_3334_1_1109 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_694

@[reducible] noncomputable def ec24948_3334_1_1110 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_731

@[reducible] noncomputable def ec24948_3334_1_1113 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_576

@[reducible] noncomputable def ec24948_3334_1_1115 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_731

@[reducible] noncomputable def ec24948_3334_1_1122 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_723

@[reducible] noncomputable def ec24948_3334_1_1123 :
    Nat :=
  Nat.mul (nat_lit 65536) ec24948_3334_1_1115

@[reducible] noncomputable def ec24948_3334_1_1125 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_723

@[reducible] noncomputable def ec24948_3334_1_1128 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_604

@[reducible] noncomputable def ec24948_3334_1_1129 :
    Nat :=
  ec24948_3334_1_765 ec24948_3334_1_743

@[reducible] noncomputable def ec24948_3334_1_1130 :
    Nat :=
  ec24948_3334_1_763 ec24948_3334_1_743

@[reducible] noncomputable def ec24948_3334_1_1133 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_604

@[reducible] noncomputable def ec24948_3334_1_1136 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_742

@[reducible] noncomputable def ec24948_3334_1_1137 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_3334_1_1129

@[reducible] noncomputable def ec24948_3334_1_1138 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_742

@[reducible] noncomputable def ec24948_3334_1_1139 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_622

@[reducible] noncomputable def ec24948_3334_1_1140 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_622

@[reducible] noncomputable def ec24948_3334_1_1145 :
    Nat :=
  ec24948_3334_1_781 ec24948_3334_1_754

@[reducible] noncomputable def ec24948_3334_1_1146 :
    Nat :=
  ec24948_3334_1_779 ec24948_3334_1_754

@[reducible] noncomputable def ec24948_3334_1_1147 :
    Nat :=
  Nat.mul (nat_lit 65536) ec24948_3334_1_1136

@[reducible] noncomputable def ec24948_3334_1_1148 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_643

@[reducible] noncomputable def ec24948_3334_1_1149 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_643

@[reducible] noncomputable def ec24948_3334_1_1150 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_3334_1_1146

@[reducible] noncomputable def ec24948_3334_1_1153 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_665

@[reducible] noncomputable def ec24948_3334_1_1155 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_665

@[reducible] noncomputable def ec24948_3334_1_1165 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_678

@[reducible] noncomputable def ec24948_3334_1_1170 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_678

@[reducible] noncomputable def ec24948_3334_1_1179 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_689

@[reducible] noncomputable def ec24948_3334_1_1184 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_689

theorem ec24948_3334_1_1191 :
    ∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec24948_3334_1_127 (ec24948_3334_1_488 g)) ec24948_3334_1_138 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec24948_3334_1_127 (nat_lit 1)) :=
  fun (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) ↦ ec24948_3334_1_555 g (nat_lit 1) ec24948_3334_1_138 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) (ec24948_3334_1_953 g)

@[reducible] noncomputable def ec24948_3334_1_1192 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_726

@[reducible] noncomputable def ec24948_3334_1_1193 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_726

@[reducible] noncomputable def ec24948_3334_1_1194 :
    Nat :=
  Nat.mul (nat_lit 65536) ec24948_3334_1_1184

@[reducible] noncomputable def ec24948_3334_1_1201 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_734

@[reducible] noncomputable def ec24948_3334_1_1202 :
    Nat :=
  Nat.add ec24948_3334_1_813 ec24948_3334_1_785

@[reducible] noncomputable def ec24948_3334_1_1204 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_734

@[reducible] noncomputable def ec24948_3334_1_1210 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_753

@[reducible] noncomputable def ec24948_3334_1_1211 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_753

@[reducible] noncomputable def ec24948_3334_1_1213 :
    Nat :=
  Nat.add ec24948_3334_1_844 ec24948_3334_1_790

@[reducible] noncomputable def ec24948_3334_1_1214 :
    Nat :=
  Nat.mul (nat_lit 2) ec24948_3334_1_1201

@[reducible] noncomputable def ec24948_3334_1_1216 :
    Nat :=
  ec24948_3334_1_4 ec24948_3334_1_1202

@[reducible] noncomputable def ec24948_3334_1_1219 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_769

@[reducible] noncomputable def ec24948_3334_1_1220 :
    Nat :=
  Nat.add ec24948_3334_1_827 ec24948_3334_1_797

@[reducible] noncomputable def ec24948_3334_1_1221 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_769

@[reducible] noncomputable def ec24948_3334_1_1224 :
    Nat :=
  Nat.add ec24948_3334_1_862 ec24948_3334_1_798

@[reducible] noncomputable def ec24948_3334_1_1226 :
    Nat :=
  Nat.add ec24948_3334_1_789 ec24948_3334_1_890

@[reducible] noncomputable def ec24948_3334_1_1227 :
    Nat :=
  Nat.mul (nat_lit 65536) ec24948_3334_1_1221

@[reducible] noncomputable def ec24948_3334_1_1228 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_791

@[reducible] noncomputable def ec24948_3334_1_1229 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_791

@[reducible] noncomputable def ec24948_3334_1_1235 :
    Nat :=
  ec24948_3334_1_4 ec24948_3334_1_1220

@[reducible] noncomputable def ec24948_3334_1_1236 :
    Nat :=
  Nat.add ec24948_3334_1_814 ec24948_3334_1_879

@[reducible] noncomputable def ec24948_3334_1_1237 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_801

@[reducible] noncomputable def ec24948_3334_1_1238 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_801

@[reducible] noncomputable def ec24948_3334_1_1247 :
    Nat :=
  ec24948_3334_1_8 ec24948_3334_1_1226

@[reducible] noncomputable def ec24948_3334_1_1254 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_816

@[reducible] noncomputable def ec24948_3334_1_1255 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_816

@[reducible] noncomputable def ec24948_3334_1_1258 :
    Nat :=
  Nat.add ec24948_3334_1_804 ec24948_3334_1_917

@[reducible] noncomputable def ec24948_3334_1_1261 :
    Nat :=
  Nat.add ec24948_3334_1_894 ec24948_3334_1_844

@[reducible] noncomputable def ec24948_3334_1_1262 :
    Nat :=
  Nat.mul (nat_lit 65536) ec24948_3334_1_1254

@[reducible] noncomputable def ec24948_3334_1_1263 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_849

@[reducible] noncomputable def ec24948_3334_1_1266 :
    Nat :=
  Nat.add ec24948_3334_1_833 ec24948_3334_1_903

@[reducible] noncomputable def ec24948_3334_1_1268 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_849

@[reducible] noncomputable def ec24948_3334_1_1270 :
    Nat :=
  ec24948_3334_1_50 ec24948_3334_1_1258

@[reducible] noncomputable def ec24948_3334_1_1272 :
    Nat :=
  ec24948_3334_1_910 ec24948_3334_1_874

@[reducible] noncomputable def ec24948_3334_1_1273 :
    Nat :=
  Nat.add ec24948_3334_1_840 ec24948_3334_1_921

@[reducible] noncomputable def ec24948_3334_1_1275 :
    Nat :=
  Nat.add ec24948_3334_1_970 ec24948_3334_1_790

@[reducible] noncomputable def ec24948_3334_1_1276 :
    Nat :=
  ec24948_3334_1_912 ec24948_3334_1_874

@[reducible] noncomputable def ec24948_3334_1_1277 :
    Nat :=
  ec24948_3334_1_8 ec24948_3334_1_1261

@[reducible] noncomputable def ec24948_3334_1_1278 :
    Nat :=
  Nat.add ec24948_3334_1_918 ec24948_3334_1_862

@[reducible] noncomputable def ec24948_3334_1_1282 :
    Nat :=
  ec24948_3334_1_50 ec24948_3334_1_1273

@[reducible] noncomputable def ec24948_3334_1_1288 :
    Nat :=
  ec24948_3334_1_50 ec24948_3334_1_1278

@[reducible] noncomputable def ec24948_3334_1_1293 :
    Nat :=
  Nat.add ec24948_3334_1_1000 ec24948_3334_1_798

@[reducible] noncomputable def ec24948_3334_1_1294 :
    Nat :=
  Nat.add ec24948_3334_1_876 ec24948_3334_1_949

@[reducible] noncomputable def ec24948_3334_1_1308 :
    Nat :=
  Nat.add ec24948_3334_1_915 ec24948_3334_1_923

@[reducible] noncomputable def ec24948_3334_1_1316 :
    Nat :=
  ec24948_3334_1_22 ec24948_3334_1_1294

@[reducible] noncomputable def ec24948_3334_1_1320 :
    Nat :=
  ec24948_3334_1_50 ec24948_3334_1_1308

@[reducible] noncomputable def ec24948_3334_1_1322 :
    Nat :=
  Nat.add ec24948_3334_1_925 ec24948_3334_1_948

@[reducible] noncomputable def ec24948_3334_1_1323 :
    Nat :=
  Nat.add ec24948_3334_1_947 ec24948_3334_1_928

@[reducible] noncomputable def ec24948_3334_1_1324 :
    Nat :=
  Nat.add ec24948_3334_1_965 ec24948_3334_1_931

@[reducible] noncomputable def ec24948_3334_1_1326 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 562949953421311)) ec24948_3334_1_1323

@[reducible] noncomputable def ec24948_3334_1_1327 :
    Nat :=
  ec24948_3334_1_57 ec24948_3334_1_1322

@[reducible] noncomputable def ec24948_3334_1_1328 :
    Nat :=
  Nat.add ec24948_3334_1_941 ec24948_3334_1_967

@[reducible] noncomputable def ec24948_3334_1_1329 :
    Nat :=
  Nat.add ec24948_3334_1_942 ec24948_3334_1_965

@[reducible] noncomputable def ec24948_3334_1_1338 :
    Nat :=
  Nat.add ec24948_3334_1_945 ec24948_3334_1_983

@[reducible] noncomputable def ec24948_3334_1_1339 :
    Nat :=
  Nat.add ec24948_3334_1_922 ec24948_3334_1_998

@[reducible] noncomputable def ec24948_3334_1_1341 :
    Nat :=
  Nat.add ec24948_3334_1_784 ec24948_3334_1_1104

@[reducible] noncomputable def ec24948_3334_1_1342 :
    Nat :=
  ec24948_3334_1_22 ec24948_3334_1_1328

@[reducible] noncomputable def ec24948_3334_1_1343 :
    Nat :=
  ec24948_3334_1_76 ec24948_3334_1_1329

@[reducible] noncomputable def ec24948_3334_1_1352 :
    Nat :=
  Nat.add ec24948_3334_1_961 ec24948_3334_1_984

@[reducible] noncomputable def ec24948_3334_1_1353 :
    Nat :=
  Nat.add ec24948_3334_1_1023 ec24948_3334_1_931

@[reducible] noncomputable def ec24948_3334_1_1354 :
    Nat :=
  Nat.add ec24948_3334_1_978 ec24948_3334_1_965

@[reducible] noncomputable def ec24948_3334_1_1357 :
    Nat :=
  ec24948_3334_1_70 ec24948_3334_1_1339

@[reducible] noncomputable def ec24948_3334_1_1359 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1341

@[reducible] noncomputable def ec24948_3334_1_1361 :
    Nat :=
  Nat.add ec24948_3334_1_1003 ec24948_3334_1_965

@[reducible] noncomputable def ec24948_3334_1_1362 :
    Nat :=
  Nat.add ec24948_3334_1_968 ec24948_3334_1_1011

@[reducible] noncomputable def ec24948_3334_1_1364 :
    Nat :=
  ec24948_3334_1_76 ec24948_3334_1_1354

@[reducible] noncomputable def ec24948_3334_1_1365 :
    Nat :=
  ec24948_3334_1_57 ec24948_3334_1_1352

@[reducible] noncomputable def ec24948_3334_1_1371 :
    Nat :=
  Nat.add ec24948_3334_1_1005 ec24948_3334_1_979

@[reducible] noncomputable def ec24948_3334_1_1372 :
    Nat :=
  Nat.add ec24948_3334_1_1130 ec24948_3334_1_802

@[reducible] noncomputable def ec24948_3334_1_1373 :
    Nat :=
  Nat.add ec24948_3334_1_803 ec24948_3334_1_1122

@[reducible] noncomputable def ec24948_3334_1_1374 :
    Nat :=
  Nat.add ec24948_3334_1_960 ec24948_3334_1_1023

@[reducible] noncomputable def ec24948_3334_1_1377 :
    Nat :=
  ec24948_3334_1_70 ec24948_3334_1_1361

@[reducible] noncomputable def ec24948_3334_1_1379 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1362

@[reducible] noncomputable def ec24948_3334_1_1391 :
    Nat :=
  Nat.add ec24948_3334_1_923 ec24948_3334_1_1066

@[reducible] noncomputable def ec24948_3334_1_1393 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1125899906670825308159)) ec24948_3334_1_1374

@[reducible] noncomputable def ec24948_3334_1_1396 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1373

@[reducible] noncomputable def ec24948_3334_1_1398 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1371

@[reducible] noncomputable def ec24948_3334_1_1399 :
    Nat :=
  ec24948_3334_1_19 ec24948_3334_1_1372

@[reducible] noncomputable def ec24948_3334_1_1414 :
    Nat :=
  Nat.add ec24948_3334_1_982 ec24948_3334_1_1058

@[reducible] noncomputable def ec24948_3334_1_1415 :
    Nat :=
  Nat.add ec24948_3334_1_997 ec24948_3334_1_1046

@[reducible] noncomputable def ec24948_3334_1_1416 :
    Nat :=
  Nat.add ec24948_3334_1_1099 ec24948_3334_1_919

@[reducible] noncomputable def ec24948_3334_1_1417 :
    Nat :=
  Nat.add ec24948_3334_1_1145 ec24948_3334_1_818

@[reducible] noncomputable def ec24948_3334_1_1419 :
    Nat :=
  Nat.add ec24948_3334_1_1020 ec24948_3334_1_1040

@[reducible] noncomputable def ec24948_3334_1_1422 :
    Nat :=
  Nat.add ec24948_3334_1_869 ec24948_3334_1_1137

@[reducible] noncomputable def ec24948_3334_1_1423 :
    Nat :=
  Nat.add ec24948_3334_1_1089 ec24948_3334_1_952

@[reducible] noncomputable def ec24948_3334_1_1424 :
    Nat :=
  Nat.add ec24948_3334_1_1041 ec24948_3334_1_1022

@[reducible] noncomputable def ec24948_3334_1_1425 :
    Nat :=
  ec24948_3334_1_19 ec24948_3334_1_1417

@[reducible] noncomputable def ec24948_3334_1_1426 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1415

@[reducible] noncomputable def ec24948_3334_1_1427 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec24948_3334_1_1416

@[reducible] noncomputable def ec24948_3334_1_1428 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1414

@[reducible] noncomputable def ec24948_3334_1_1429 :
    Nat :=
  Nat.add ec24948_3334_1_967 ec24948_3334_1_1096

@[reducible] noncomputable def ec24948_3334_1_1431 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1422

@[reducible] noncomputable def ec24948_3334_1_1434 :
    Nat :=
  ec24948_3334_1_31 ec24948_3334_1_1419

@[reducible] noncomputable def ec24948_3334_1_1435 :
    Nat :=
  ec24948_3334_1_68 ec24948_3334_1_1423

@[reducible] noncomputable def ec24948_3334_1_1436 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1424

@[reducible] noncomputable def ec24948_3334_1_1437 :
    Nat :=
  Nat.add ec24948_3334_1_1048 ec24948_3334_1_1052

@[reducible] noncomputable def ec24948_3334_1_1439 :
    Nat :=
  Nat.add ec24948_3334_1_1047 ec24948_3334_1_1053

@[reducible] noncomputable def ec24948_3334_1_1440 :
    Nat :=
  Nat.add ec24948_3334_1_1025 ec24948_3334_1_1079

@[reducible] noncomputable def ec24948_3334_1_1445 :
    Nat :=
  Nat.add ec24948_3334_1_900 ec24948_3334_1_1150

@[reducible] noncomputable def ec24948_3334_1_1449 :
    Nat :=
  ec24948_3334_1_31 ec24948_3334_1_1439

@[reducible] noncomputable def ec24948_3334_1_1460 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1440

@[reducible] noncomputable def ec24948_3334_1_1461 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1445

@[reducible] noncomputable def ec24948_3334_1_1463 :
    Nat :=
  Nat.add ec24948_3334_1_1216 ec24948_3334_1_811

@[reducible] noncomputable def ec24948_3334_1_1466 :
    Nat :=
  Nat.add ec24948_3334_1_783 ec24948_3334_1_1236

@[reducible] noncomputable def ec24948_3334_1_1467 :
    Nat :=
  Nat.add ec24948_3334_1_1019 ec24948_3334_1_1110

@[reducible] noncomputable def ec24948_3334_1_1468 :
    Nat :=
  Nat.add ec24948_3334_1_1153 ec24948_3334_1_940

@[reducible] noncomputable def ec24948_3334_1_1469 :
    Nat :=
  Nat.add ec24948_3334_1_1063 ec24948_3334_1_1080

@[reducible] noncomputable def ec24948_3334_1_1470 :
    Nat :=
  Nat.add ec24948_3334_1_1081 ec24948_3334_1_1062

@[reducible] noncomputable def ec24948_3334_1_1471 :
    Nat :=
  Nat.add ec24948_3334_1_1067 ec24948_3334_1_1082

@[reducible] noncomputable def ec24948_3334_1_1472 :
    Nat :=
  Nat.add ec24948_3334_1_831 ec24948_3334_1_1213

@[reducible] noncomputable def ec24948_3334_1_1475 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1467

@[reducible] noncomputable def ec24948_3334_1_1476 :
    Nat :=
  ec24948_3334_1_68 ec24948_3334_1_1472

@[reducible] noncomputable def ec24948_3334_1_1477 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1470

@[reducible] noncomputable def ec24948_3334_1_1478 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1471

@[reducible] noncomputable def ec24948_3334_1_1479 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1466

@[reducible] noncomputable def ec24948_3334_1_1481 :
    Nat :=
  Nat.add ec24948_3334_1_1077 ec24948_3334_1_1090

@[reducible] noncomputable def ec24948_3334_1_1483 :
    Nat :=
  Nat.add ec24948_3334_1_1235 ec24948_3334_1_823

@[reducible] noncomputable def ec24948_3334_1_1488 :
    Nat :=
  Nat.add ec24948_3334_1_1204 ec24948_3334_1_932

@[reducible] noncomputable def ec24948_3334_1_1490 :
    Nat :=
  Nat.add ec24948_3334_1_881 ec24948_3334_1_1224

@[reducible] noncomputable def ec24948_3334_1_1493 :
    Nat :=
  Nat.add ec24948_3334_1_1103 ec24948_3334_1_1078

@[reducible] noncomputable def ec24948_3334_1_1494 :
    Nat :=
  Nat.add ec24948_3334_1_800 ec24948_3334_1_1266

theorem ec24948_3334_1_1500 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec24948_3334_1_127 ec24948_3334_1_807 ec24948_3334_1_33 ec24948_3334_1_303 :=
  ec24948_3334_1_166 ec24948_3334_1_807 ec24948_3334_1_33 ec24948_3334_1_668 ec24948_3334_1_303 ec24948_3334_1_901

@[reducible] noncomputable def ec24948_3334_1_1504 :
    Nat :=
  Nat.add ec24948_3334_1_1061 ec24948_3334_1_1128

@[reducible] noncomputable def ec24948_3334_1_1505 :
    Nat :=
  Nat.add ec24948_3334_1_1211 ec24948_3334_1_931

@[reducible] noncomputable def ec24948_3334_1_1507 :
    Nat :=
  Nat.add ec24948_3334_1_1054 ec24948_3334_1_1138

@[reducible] noncomputable def ec24948_3334_1_1508 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1494

@[reducible] noncomputable def ec24948_3334_1_1509 :
    Nat :=
  ec24948_3334_1_68 ec24948_3334_1_1490

@[reducible] noncomputable def ec24948_3334_1_1510 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1493

@[reducible] noncomputable def ec24948_3334_1_1511 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 45035996273704959)) ec24948_3334_1_1488

@[reducible] noncomputable def ec24948_3334_1_1514 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1507

@[reducible] noncomputable def ec24948_3334_1_1515 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1504

@[reducible] noncomputable def ec24948_3334_1_1516 :
    Nat :=
  Nat.add ec24948_3334_1_1129 ec24948_3334_1_1095

@[reducible] noncomputable def ec24948_3334_1_1517 :
    Nat :=
  Nat.add ec24948_3334_1_1102 ec24948_3334_1_1107

@[reducible] noncomputable def ec24948_3334_1_1518 :
    Nat :=
  Nat.add ec24948_3334_1_1125 ec24948_3334_1_1100

@[reducible] noncomputable def ec24948_3334_1_1520 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1516

@[reducible] noncomputable def ec24948_3334_1_1522 :
    Nat :=
  Nat.add ec24948_3334_1_1113 ec24948_3334_1_1133

@[reducible] noncomputable def ec24948_3334_1_1523 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1518

@[reducible] noncomputable def ec24948_3334_1_1524 :
    Nat :=
  Nat.add ec24948_3334_1_1146 ec24948_3334_1_1109

@[reducible] noncomputable def ec24948_3334_1_1526 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1524

@[reducible] noncomputable def ec24948_3334_1_1529 :
    Nat :=
  Nat.add ec24948_3334_1_1139 ec24948_3334_1_1149

@[reducible] noncomputable def ec24948_3334_1_1537 :
    Nat :=
  Nat.add ec24948_3334_1_1193 ec24948_3334_1_1140

@[reducible] noncomputable def ec24948_3334_1_1539 :
    Nat :=
  Nat.add ec24948_3334_1_1238 ec24948_3334_1_1091

@[reducible] noncomputable def ec24948_3334_1_1542 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1537

@[reducible] noncomputable def ec24948_3334_1_1543 :
    Nat :=
  Nat.add ec24948_3334_1_1170 ec24948_3334_1_1179

@[reducible] noncomputable def ec24948_3334_1_1546 :
    Nat :=
  Nat.add ec24948_3334_1_1201 ec24948_3334_1_1148

@[reducible] noncomputable def ec24948_3334_1_1549 :
    Nat :=
  Nat.add ec24948_3334_1_955 ec24948_3334_1_1326

@[reducible] noncomputable def ec24948_3334_1_1551 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1546

@[reducible] noncomputable def ec24948_3334_1_1554 :
    Nat :=
  Nat.add ec24948_3334_1_1098 ec24948_3334_1_1276

@[reducible] noncomputable def ec24948_3334_1_1556 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1554

@[reducible] noncomputable def ec24948_3334_1_1557 :
    Nat :=
  Nat.add ec24948_3334_1_1123 ec24948_3334_1_1275

@[reducible] noncomputable def ec24948_3334_1_1560 :
    Nat :=
  ec24948_3334_1_68 ec24948_3334_1_1557

@[reducible] noncomputable def ec24948_3334_1_1561 :
    Nat :=
  Nat.add ec24948_3334_1_1228 ec24948_3334_1_1192

@[reducible] noncomputable def ec24948_3334_1_1563 :
    Nat :=
  Nat.add ec24948_3334_1_958 ec24948_3334_1_1391

@[reducible] noncomputable def ec24948_3334_1_1565 :
    Nat :=
  Nat.add ec24948_3334_1_1219 ec24948_3334_1_1201

@[reducible] noncomputable def ec24948_3334_1_1567 :
    Nat :=
  ec24948_3334_1_72 ec24948_3334_1_1563

@[reducible] noncomputable def ec24948_3334_1_1568 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1561

@[reducible] noncomputable def ec24948_3334_1_1571 :
    Nat :=
  Nat.add ec24948_3334_1_1147 ec24948_3334_1_1293

@[reducible] noncomputable def ec24948_3334_1_1572 :
    Nat :=
  ec24948_3334_1_68 ec24948_3334_1_1571

@[reducible] noncomputable def ec24948_3334_1_1575 :
    Nat :=
  Nat.add ec24948_3334_1_1268 ec24948_3334_1_1214

@[reducible] noncomputable def ec24948_3334_1_1576 :
    Nat :=
  Nat.add ec24948_3334_1_1001 ec24948_3334_1_1429

@[reducible] noncomputable def ec24948_3334_1_1577 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1575

@[reducible] noncomputable def ec24948_3334_1_1579 :
    Nat :=
  ec24948_3334_1_68 ec24948_3334_1_1576

@[reducible] noncomputable def ec24948_3334_1_1580 :
    Nat :=
  Nat.add ec24948_3334_1_1437 ec24948_3334_1_1018

@[reducible] noncomputable def ec24948_3334_1_1582 :
    Nat :=
  Nat.add ec24948_3334_1_1255 ec24948_3334_1_1263

@[reducible] noncomputable def ec24948_3334_1_1583 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1580

@[reducible] noncomputable def ec24948_3334_1_1591 :
    Nat :=
  Nat.add ec24948_3334_1_1194 ec24948_3334_1_1353

@[reducible] noncomputable def ec24948_3334_1_1592 :
    Nat :=
  Nat.add ec24948_3334_1_1469 ec24948_3334_1_1057

@[reducible] noncomputable def ec24948_3334_1_1594 :
    Nat :=
  Nat.add ec24948_3334_1_1481 ec24948_3334_1_1049

@[reducible] noncomputable def ec24948_3334_1_1595 :
    Nat :=
  ec24948_3334_1_76 ec24948_3334_1_1591

@[reducible] noncomputable def ec24948_3334_1_1596 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1592

@[reducible] noncomputable def ec24948_3334_1_1599 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1594

@[reducible] noncomputable def ec24948_3334_1_1603 :
    Nat :=
  Nat.add ec24948_3334_1_1237 ec24948_3334_1_1338

@[reducible] noncomputable def ec24948_3334_1_1604 :
    Nat :=
  Nat.add ec24948_3334_1_1262 ec24948_3334_1_1324

@[reducible] noncomputable def ec24948_3334_1_1606 :
    Nat :=
  Nat.add ec24948_3334_1_1282 ec24948_3334_1_1320

@[reducible] noncomputable def ec24948_3334_1_1607 :
    Nat :=
  ec24948_3334_1_76 ec24948_3334_1_1603

@[reducible] noncomputable def ec24948_3334_1_1608 :
    Nat :=
  ec24948_3334_1_76 ec24948_3334_1_1604

@[reducible] noncomputable def ec24948_3334_1_1611 :
    Nat :=
  Nat.add ec24948_3334_1_1517 ec24948_3334_1_1065

@[reducible] noncomputable def ec24948_3334_1_1612 :
    Nat :=
  ec24948_3334_1_58 ec24948_3334_1_1611

@[reducible] noncomputable def ec24948_3334_1_1615 :
    Nat :=
  Nat.add ec24948_3334_1_1247 ec24948_3334_1_1398

@[reducible] noncomputable def ec24948_3334_1_1619 :
    Nat :=
  Nat.add ec24948_3334_1_1522 ec24948_3334_1_1105

@[reducible] noncomputable def ec24948_3334_1_1620 :
    Nat :=
  Nat.add ec24948_3334_1_1316 ec24948_3334_1_1342

@[reducible] noncomputable def ec24948_3334_1_1622 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1619

@[reducible] noncomputable def ec24948_3334_1_1624 :
    Nat :=
  Nat.add ec24948_3334_1_1270 ec24948_3334_1_1436

@[reducible] noncomputable def ec24948_3334_1_1631 :
    Nat :=
  Nat.add ec24948_3334_1_1529 ec24948_3334_1_1108

@[reducible] noncomputable def ec24948_3334_1_1633 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1631

@[reducible] noncomputable def ec24948_3334_1_1634 :
    Nat :=
  Nat.add ec24948_3334_1_1343 ec24948_3334_1_1364

@[reducible] noncomputable def ec24948_3334_1_1635 :
    Nat :=
  Nat.add ec24948_3334_1_1272 ec24948_3334_1_1468

@[reducible] noncomputable def ec24948_3334_1_1636 :
    Nat :=
  Nat.add ec24948_3334_1_1227 ec24948_3334_1_1505

@[reducible] noncomputable def ec24948_3334_1_1637 :
    Nat :=
  ec24948_3334_1_76 ec24948_3334_1_1636

@[reducible] noncomputable def ec24948_3334_1_1639 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1635

@[reducible] noncomputable def ec24948_3334_1_1640 :
    Nat :=
  Nat.add ec24948_3334_1_1377 ec24948_3334_1_1393

@[reducible] noncomputable def ec24948_3334_1_1643 :
    Nat :=
  Nat.add ec24948_3334_1_1155 ec24948_3334_1_1543

@[reducible] noncomputable def ec24948_3334_1_1644 :
    Nat :=
  Nat.add ec24948_3334_1_1396 ec24948_3334_1_1425

@[reducible] noncomputable def ec24948_3334_1_1645 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1643

@[reducible] noncomputable def ec24948_3334_1_1646 :
    Nat :=
  Nat.add ec24948_3334_1_1210 ec24948_3334_1_1539

@[reducible] noncomputable def ec24948_3334_1_1648 :
    Nat :=
  Nat.add ec24948_3334_1_1357 ec24948_3334_1_1477

@[reducible] noncomputable def ec24948_3334_1_1649 :
    Nat :=
  Nat.add ec24948_3334_1_1431 ec24948_3334_1_1428

@[reducible] noncomputable def ec24948_3334_1_1651 :
    Nat :=
  ec24948_3334_1_76 ec24948_3334_1_1646

@[reducible] noncomputable def ec24948_3334_1_1653 :
    Nat :=
  Nat.add ec24948_3334_1_1165 ec24948_3334_1_1565

@[reducible] noncomputable def ec24948_3334_1_1654 :
    Nat :=
  Nat.add ec24948_3334_1_1434 ec24948_3334_1_1449

@[reducible] noncomputable def ec24948_3334_1_1656 :
    Nat :=
  Nat.add ec24948_3334_1_1435 ec24948_3334_1_1460

@[reducible] noncomputable def ec24948_3334_1_1658 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1653

@[reducible] noncomputable def ec24948_3334_1_1660 :
    Nat :=
  Nat.add ec24948_3334_1_1379 ec24948_3334_1_1510

@[reducible] noncomputable def ec24948_3334_1_1662 :
    Nat :=
  Nat.add ec24948_3334_1_1520 ec24948_3334_1_1359

@[reducible] noncomputable def ec24948_3334_1_1671 :
    Nat :=
  Nat.add ec24948_3334_1_1426 ec24948_3334_1_1523

@[reducible] noncomputable def ec24948_3334_1_1677 :
    Nat :=
  Nat.add ec24948_3334_1_1229 ec24948_3334_1_1582

@[reducible] noncomputable def ec24948_3334_1_1679 :
    Nat :=
  ec24948_3334_1_40 ec24948_3334_1_1677

@[reducible] noncomputable def ec24948_3334_1_1682 :
    Nat :=
  Nat.add ec24948_3334_1_1427 ec24948_3334_1_1549

@[reducible] noncomputable def ec24948_3334_1_1684 :
    Nat :=
  Nat.add ec24948_3334_1_1478 ec24948_3334_1_1542

@[reducible] noncomputable def ec24948_3334_1_1686 :
    Nat :=
  Nat.add ec24948_3334_1_1277 ec24948_3334_1_1606

@[reducible] noncomputable def ec24948_3334_1_1690 :
    Nat :=
  Nat.add ec24948_3334_1_1288 ec24948_3334_1_1620

@[reducible] noncomputable def ec24948_3334_1_1691 :
    Nat :=
  Nat.add ec24948_3334_1_1327 ec24948_3334_1_1615

@[reducible] noncomputable def ec24948_3334_1_1694 :
    Nat :=
  Nat.add ec24948_3334_1_1577 ec24948_3334_1_1515

@[reducible] noncomputable def ec24948_3334_1_1696 :
    Nat :=
  Nat.add ec24948_3334_1_1476 ec24948_3334_1_1599

@[reducible] noncomputable def ec24948_3334_1_1698 :
    Nat :=
  Nat.add ec24948_3334_1_1365 ec24948_3334_1_1624

@[reducible] noncomputable def ec24948_3334_1_1701 :
    Nat :=
  Nat.add ec24948_3334_1_1551 ec24948_3334_1_1568

@[reducible] noncomputable def ec24948_3334_1_1710 :
    Nat :=
  Nat.add ec24948_3334_1_1509 ec24948_3334_1_1612

@[reducible] noncomputable def ec24948_3334_1_1714 :
    Nat :=
  Nat.add ec24948_3334_1_1583 ec24948_3334_1_1560

@[reducible] noncomputable def ec24948_3334_1_1715 :
    Nat :=
  Nat.add ec24948_3334_1_1399 ec24948_3334_1_1649

@[reducible] noncomputable def ec24948_3334_1_1716 :
    Nat :=
  Nat.add ec24948_3334_1_1596 ec24948_3334_1_1572

@[reducible] noncomputable def ec24948_3334_1_1717 :
    Nat :=
  Nat.add ec24948_3334_1_1461 ec24948_3334_1_1656

@[reducible] noncomputable def ec24948_3334_1_1718 :
    Nat :=
  Nat.add ec24948_3334_1_1556 ec24948_3334_1_1622

@[reducible] noncomputable def ec24948_3334_1_1724 :
    Nat :=
  Nat.add ec24948_3334_1_1526 ec24948_3334_1_1644

@[reducible] noncomputable def ec24948_3334_1_1730 :
    Nat :=
  Nat.add ec24948_3334_1_1595 ec24948_3334_1_1633

@[reducible] noncomputable def ec24948_3334_1_1731 :
    Nat :=
  Nat.add ec24948_3334_1_1567 ec24948_3334_1_1660

@[reducible] noncomputable def ec24948_3334_1_1733 :
    Nat :=
  Nat.add ec24948_3334_1_1463 ec24948_3334_1_1686

@[reducible] noncomputable def ec24948_3334_1_1738 :
    Nat :=
  Nat.add ec24948_3334_1_1483 ec24948_3334_1_1690

@[reducible] noncomputable def ec24948_3334_1_1739 :
    Nat :=
  Nat.add ec24948_3334_1_1651 ec24948_3334_1_1607

@[reducible] noncomputable def ec24948_3334_1_1740 :
    Nat :=
  Nat.add ec24948_3334_1_1579 ec24948_3334_1_1671

@[reducible] noncomputable def ec24948_3334_1_1741 :
    Nat :=
  Nat.add ec24948_3334_1_1634 ec24948_3334_1_1640

@[reducible] noncomputable def ec24948_3334_1_1743 :
    Nat :=
  Nat.add ec24948_3334_1_1479 ec24948_3334_1_1696

@[reducible] noncomputable def ec24948_3334_1_1745 :
    Nat :=
  Nat.add ec24948_3334_1_1645 ec24948_3334_1_1639

@[reducible] noncomputable def ec24948_3334_1_1751 :
    Nat :=
  Nat.add ec24948_3334_1_1679 ec24948_3334_1_1608

@[reducible] noncomputable def ec24948_3334_1_1753 :
    Nat :=
  Nat.add ec24948_3334_1_1658 ec24948_3334_1_1637

@[reducible] noncomputable def ec24948_3334_1_1754 :
    Nat :=
  Nat.add ec24948_3334_1_1508 ec24948_3334_1_1710

@[reducible] noncomputable def ec24948_3334_1_1756 :
    Nat :=
  Nat.add ec24948_3334_1_1475 ec24948_3334_1_1714

@[reducible] noncomputable def ec24948_3334_1_1758 :
    Nat :=
  Nat.add ec24948_3334_1_1654 ec24948_3334_1_1648

@[reducible] noncomputable def ec24948_3334_1_1762 :
    Nat :=
  Nat.add ec24948_3334_1_1514 ec24948_3334_1_1716

@[reducible] noncomputable def ec24948_3334_1_1773 :
    Nat :=
  Nat.add ec24948_3334_1_1511 ec24948_3334_1_1739

@[reducible] noncomputable def ec24948_3334_1_1782 :
    Nat :=
  Nat.add ec24948_3334_1_1662 ec24948_3334_1_1715

@[reducible] noncomputable def ec24948_3334_1_1786 :
    Nat :=
  Nat.add ec24948_3334_1_1684 ec24948_3334_1_1701

@[reducible] noncomputable def ec24948_3334_1_1801 :
    Nat :=
  Nat.add ec24948_3334_1_1682 ec24948_3334_1_1741

@[reducible] noncomputable def ec24948_3334_1_1802 :
    Nat :=
  Nat.add ec24948_3334_1_1691 ec24948_3334_1_1731

@[reducible] noncomputable def ec24948_3334_1_1804 :
    Nat :=
  Nat.add ec24948_3334_1_1724 ec24948_3334_1_1717

@[reducible] noncomputable def ec24948_3334_1_1806 :
    Nat :=
  Nat.add ec24948_3334_1_1698 ec24948_3334_1_1740

@[reducible] noncomputable def ec24948_3334_1_1808 :
    Nat :=
  Nat.add ec24948_3334_1_1694 ec24948_3334_1_1751

@[reducible] noncomputable def ec24948_3334_1_1809 :
    Nat :=
  Nat.add ec24948_3334_1_1730 ec24948_3334_1_1718

@[reducible] noncomputable def ec24948_3334_1_1826 :
    Nat :=
  Nat.add ec24948_3334_1_1745 ec24948_3334_1_1753

@[reducible] noncomputable def ec24948_3334_1_1827 :
    Nat :=
  Nat.add ec24948_3334_1_1743 ec24948_3334_1_1756

@[reducible] noncomputable def ec24948_3334_1_1831 :
    Nat :=
  Nat.add ec24948_3334_1_1754 ec24948_3334_1_1762

@[reducible] noncomputable def ec24948_3334_1_1861 :
    Nat :=
  Nat.add ec24948_3334_1_1758 ec24948_3334_1_1786

@[reducible] noncomputable def ec24948_3334_1_1864 :
    Nat :=
  Nat.add ec24948_3334_1_1733 ec24948_3334_1_1802

@[reducible] noncomputable def ec24948_3334_1_1882 :
    Nat :=
  Nat.add ec24948_3334_1_1738 ec24948_3334_1_1806

@[reducible] noncomputable def ec24948_3334_1_1897 :
    Nat :=
  Nat.add ec24948_3334_1_1773 ec24948_3334_1_1808

@[reducible] noncomputable def ec24948_3334_1_1919 :
    Nat :=
  Nat.add ec24948_3334_1_1782 ec24948_3334_1_1827

@[reducible] noncomputable def ec24948_3334_1_1922 :
    Nat :=
  Nat.add ec24948_3334_1_1809 ec24948_3334_1_1826

@[reducible] noncomputable def ec24948_3334_1_1923 :
    Nat :=
  Nat.add ec24948_3334_1_1804 ec24948_3334_1_1831

@[reducible] noncomputable def ec24948_3334_1_1924 :
    Nat :=
  Nat.add ec24948_3334_1_1801 ec24948_3334_1_1861

@[reducible] noncomputable def ec24948_3334_1_1929 :
    Nat :=
  Nat.add ec24948_3334_1_1897 ec24948_3334_1_1922

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Transfer_GaloisAction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite Galois action

See also `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GaloisUltraproduct`. For a family of Galois
extensions N of ℚ, the internal Galois group acts on `M.ty N`
with invariants the internal rationals; also a relative
fixed-point property holds for intermediate fields. In case
of bounded degree, the group is externally finite.

`Symmetry` packages this abstractly, with conjugates of an
embedding of a given subfield F. `symmetry` gives it as a
model event.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}
variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]

namespace Galois

variable {N} {M : ManySortedModel C}

variable (N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_235 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_165.{u} C N ec_h2 ec_h3 M → ec23990_3402_1_230.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (ec23990_3402_1_230.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (ec_h5 : ∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) ↦ ec23990_3402_1_232.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 (@OAI.NumberTheory.EffectiveVojta.Transfer.Galois.finite.{u} C N ec_h2 ec_h3 ec_h5)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_236 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (c : C) → (ec23990_3402_1_2.{u} C F c → Prop) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) ↦ @Exists.{1} (ec23990_3402_1_2.{u} C F c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_237 :
    ∀ (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) {a : ec23990_3402_1_4.{u} C N c}, @Eq.{1} (ec23990_3402_1_4.{u} C N c) a a :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) ↦ @rfl.{1} (ec23990_3402_1_4.{u} C N c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_238 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (c : C) → ec23990_3402_1_4.{u} C N c → ec23990_3402_1_4.{u} C N c → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) ↦ @Eq.{1} (ec23990_3402_1_4.{u} C N c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_239 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (c : C) → (inst : CommSemiring.{0} Rat) → (inst_1 : Semiring.{0} (ec23990_3402_1_4.{u} C N c)) → (inst_2 : @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) inst inst_1) → Group.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) inst inst_1 inst_1 inst_2 inst_2) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) ↦ @AlgEquiv.aut.{0, 0} Rat (ec23990_3402_1_4.{u} C N c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_240 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (c : C) → DivisionRing.{0} (ec23990_3402_1_2.{u} C F c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (c : C) ↦ @Field.toDivisionRing.{0} (ec23990_3402_1_2.{u} C F c) (ec_h0 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_241 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → DivisionRing.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ @Field.toDivisionRing.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_242 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (c : C) → ec23990_3402_1_4.{u} C N c → Type :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) (x : ec23990_3402_1_4.{u} C N c) ↦ ec23990_3402_1_4.{u} C N c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_243 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (c : C) → (inst : CommSemiring.{0} Rat) → (inst_1 inst_2 : Semiring.{0} (ec23990_3402_1_4.{u} C N c)) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) inst inst_1 → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) inst inst_2 → Type :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) ↦ @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_244 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (c : C) → (inst : CommSemiring.{0} Rat) → (inst_1 inst_2 : Semiring.{0} (ec23990_3402_1_4.{u} C N c)) → (inst_3 : @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) inst inst_1) → (inst_4 : @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) inst inst_2) → FunLike.{1, 1, 1} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) inst inst_1 inst_2 inst_3 inst_4) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) ↦ @AlgEquiv.instFunLike.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_245 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → @CharZero.{0} (ec23990_3402_1_4.{u} C N c) (@AddGroupWithOne.toAddMonoidWithOne.{0} (ec23990_3402_1_4.{u} C N c) (@Ring.toAddGroupWithOne.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c)))) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ @DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_246 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (c : C) → Semiring.{0} (ec23990_3402_1_2.{u} C F c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (c : C) ↦ @CommSemiring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Field.toSemifield.{0} (ec23990_3402_1_2.{u} C F c) (ec_h0 c)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_247 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → Semiring.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ @CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_248 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_245.{u} C N ec_h2 c (ec23990_3402_1_126.{u} C N ec_h2 ec_h3 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_249 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_245.{u} C N ec_h2 c (@NumberField.to_charZero.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c) (ec_h3 c))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_250 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (c : C) → @Algebra.{0, 0} Rat (ec23990_3402_1_2.{u} C F c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@DivisionRing.toRing.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_240.{u} C F ec_h0 c))) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (c : C) ↦ @DivisionRing.toRatAlgebra.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_240.{u} C F ec_h0 c) (@NumberField.to_charZero.{0} (ec23990_3402_1_2.{u} C F c) (ec_h0 c) (ec_h1 c))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_251 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (c : C) → NonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (c : C) ↦ @Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_246.{u} C F ec_h0 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_252 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → NonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ @Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_247.{u} C N ec_h2 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_253 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → @Subgroup.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} Rat (@Field.toSemifield.{0} Rat Rat.instField)) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) (@AlgEquiv.aut.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} Rat (@Field.toSemifield.{0} Rat Rat.instField)) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @ec23990_3402_1_3 (ec23990_3402_1_4.{u} C N c) (ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_254 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → Group.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_239.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_255 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → FunLike.{1, 1, 1} (@RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ @RingHom.instFunLike.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_256 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @AlgHom.{0, 0, 0} Rat (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} Rat (@Field.toSemifield.{0} Rat Rat.instField)) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Field.toSemifield.{0} (ec23990_3402_1_2.{u} C F c) (ec_h0 c)))) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (ec23990_3402_1_250.{u} C F ec_h0 ec_h1 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → @IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @AlgHom.fieldRange.{0, 0, 0} Rat (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h0 c) (ec_h2 c) (ec23990_3402_1_250.{u} C F ec_h0 ec_h1 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_257 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Ring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@DivisionRing.toRing.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_240.{u} C F ec_h0 c)))) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c)))) → @AlgHom.{0, 0, 0} Rat (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@DivisionRing.toRing.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_240.{u} C F ec_h0 c))) (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c))) (ec23990_3402_1_250.{u} C F ec_h0 ec_h1 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @RingHom.toRatAlgHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_240.{u} C F ec_h0 c)) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c)) (ec23990_3402_1_250.{u} C F ec_h0 ec_h1 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_258 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_252.{u} C N ec_h2 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ @RingHom.comp.{0, 0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) (ec23990_3402_1_252.{u} C N ec_h2 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_259 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) → @AlgHom.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @AlgEquiv.toAlgHom.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_260 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @AlgHom.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) → @RingHom.{0, 0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_247.{u} C N ec_h2 c)) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_247.{u} C N ec_h2 c)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @AlgHom.toRingHom.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_261 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @AlgHom.{0, 0, 0} Rat (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) ec23990_3402_1_18 (ec23990_3402_1_246.{u} C F ec_h0 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_250.{u} C F ec_h0 ec_h1 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_246.{u} C F ec_h0 c)) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_247.{u} C N ec_h2 c)) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @AlgHom.toRingHom.{0, 0, 0} Rat (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) ec23990_3402_1_18 (ec23990_3402_1_246.{u} C F ec_h0 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_250.{u} C F ec_h0 ec_h1 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_262 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → {p : ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → Prop} → @Subtype.{1} (ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) p → ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @Subtype.val.{1} (ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_263 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → ec23990_3402_1_4.{u} C N c → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @Membership.mem.{0, 0} (ec23990_3402_1_4.{u} C N c) (@IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) (@SetLike.instMembership.{0, 0} (@IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_4.{u} C N c) (@IntermediateField.instSetLike.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_264 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_2.{u} C F c → ec23990_3402_1_4.{u} C N c :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (ec23990_3402_1_2.{u} C F c) (fun (x : ec23990_3402_1_2.{u} C F c) ↦ ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_255.{u} C F ec_h0 N ec_h2 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_265 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) → (a : ec23990_3402_1_4.{u} C N c) → ec23990_3402_1_242.{u} C N c a :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @DFunLike.coe.{1, 1, 1} (ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_242.{u} C N c) (ec23990_3402_1_244.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_266 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @Subgroup.{0} (ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_254.{u} C N ec_h2 ec_h3 c) → ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @Membership.mem.{0, 0} (ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) (@Subgroup.{0} (ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_254.{u} C N ec_h2 ec_h3 c)) (@SetLike.instMembership.{0, 0} (@Subgroup.{0} (ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_254.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) (@Subgroup.instSetLike.{0} (ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_254.{u} C N ec_h2 ec_h3 c)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_267 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → (ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (e : ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) ↦ And (∀ (g h : ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)) (x : ec23990_3402_1_2.{u} C F c), ec23990_3402_1_238.{u} C N c (ec23990_3402_1_265.{u} C N ec_h2 ec_h3 c g (ec23990_3402_1_264.{u} C F ec_h0 N ec_h2 c (e h) x)) (ec23990_3402_1_264.{u} C F ec_h0 N ec_h2 c (e (@HMul.hMul.{0, 0, 0} (ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)) (@instHMul.{0} (ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)) (@MulOne.toMul.{0} (ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)) (@MulOneClass.toMulOne.{0} (ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)) (@Monoid.toMulOneClass.{0} (ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)) (@DivInvMonoid.toMonoid.{0} (ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)) (@Group.toDivInvMonoid.{0} (ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_239.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)))))))) g h)) x)) (And (∀ (g : ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)) (q : Rat), ec23990_3402_1_238.{u} C N c (ec23990_3402_1_264.{u} C F ec_h0 N ec_h2 c (e g) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} Rat (ec23990_3402_1_2.{u} C F c) ec23990_3402_1_42 (ec23990_3402_1_251.{u} C F ec_h0 c)) Rat (fun (x : Rat) ↦ ec23990_3402_1_2.{u} C F c) (@RingHom.instFunLike.{0, 0} Rat (ec23990_3402_1_2.{u} C F c) ec23990_3402_1_42 (ec23990_3402_1_251.{u} C F ec_h0 c)) (@Rat.castHom.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_240.{u} C F ec_h0 c) (ec23990_3402_1_17.{u} C F ec_h0 ec_h1 c)) q)) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) ec23990_3402_1_42 (ec23990_3402_1_252.{u} C N ec_h2 c)) Rat (fun (x : Rat) ↦ ec23990_3402_1_4.{u} C N c) (@RingHom.instFunLike.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) ec23990_3402_1_42 (ec23990_3402_1_252.{u} C N ec_h2 c)) (@Rat.castHom.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c) (ec23990_3402_1_22.{u} C N ec_h2 ec_h3 c)) q)) (∀ (g : ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)) (z : ec23990_3402_1_4.{u} C N c), (∀ (j : ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c)), (∀ (x : ec23990_3402_1_2.{u} C F c), ec23990_3402_1_238.{u} C N c (ec23990_3402_1_265.{u} C N ec_h2 ec_h3 c j (ec23990_3402_1_264.{u} C F ec_h0 N ec_h2 c (e g) x)) (ec23990_3402_1_264.{u} C F ec_h0 N ec_h2 c (e g) x)) → ec23990_3402_1_238.{u} C N c (ec23990_3402_1_265.{u} C N ec_h2 ec_h3 c j z) z) → ec23990_3402_1_236.{u} C F c fun (y : ec23990_3402_1_2.{u} C F c) ↦ ec23990_3402_1_238.{u} C N c (ec23990_3402_1_264.{u} C F ec_h0 N ec_h2 c (e g) y) z))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_268 :
    ∀ (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) {a : ec23990_3402_1_4.{u} C N c}, @Eq.{1} (ec23990_3402_1_4.{u} C N c) a a :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) ↦ @ec23990_3402_1_237.{u} C N c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_269 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (c : C) → ec23990_3402_1_4.{u} C N c → ec23990_3402_1_4.{u} C N c → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) ↦ ec23990_3402_1_238.{u} C N c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_270 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (c : C) → (inst : CommSemiring.{0} Rat) → (inst_1 inst_2 : Semiring.{0} (ec23990_3402_1_4.{u} C N c)) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) inst inst_1 → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) inst inst_2 → Type :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) ↦ ec23990_3402_1_243.{u} C N c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_271 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → DivisionRing.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ ec23990_3402_1_241.{u} C N ec_h2 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_272 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (c : C) → DivisionRing.{0} (ec23990_3402_1_2.{u} C F c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (c : C) ↦ ec23990_3402_1_240.{u} C F ec_h0 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_273 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → Semiring.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ ec23990_3402_1_247.{u} C N ec_h2 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_274 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (c : C) → NonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (c : C) ↦ ec23990_3402_1_251.{u} C F ec_h0 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_275 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → NonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ ec23990_3402_1_252.{u} C N ec_h2 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_276 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @Subgroup.{0} (ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_254.{u} C N ec_h2 ec_h3 c) → ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_266.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_277 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_278 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @AlgHom.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) → @RingHom.{0, 0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_247.{u} C N ec_h2 c)) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_247.{u} C N ec_h2 c)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_260.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_279 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) → @AlgHom.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_259.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_280 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_281 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → {p : ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → Prop} → @Subtype.{1} (ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) p → ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ @ec23990_3402_1_262.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_282 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → ec23990_3402_1_4.{u} C N c → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_263.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_283 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → @Subgroup.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} Rat (@Field.toSemifield.{0} Rat Rat.instField)) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) (@AlgEquiv.aut.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} Rat (@Field.toSemifield.{0} Rat Rat.instField)) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_253.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_284 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c) → (a : ec23990_3402_1_4.{u} C N c) → ec23990_3402_1_242.{u} C N c a :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_265.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_285 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_252.{u} C N ec_h2 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ ec23990_3402_1_258.{u} C F ec_h0 N ec_h2 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_286 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_2.{u} C F c → ec23990_3402_1_4.{u} C N c :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ ec23990_3402_1_264.{u} C F ec_h0 N ec_h2 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_287 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @AlgHom.{0, 0, 0} Rat (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} Rat (@Field.toSemifield.{0} Rat Rat.instField)) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Field.toSemifield.{0} (ec23990_3402_1_2.{u} C F c) (ec_h0 c)))) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (ec23990_3402_1_250.{u} C F ec_h0 ec_h1 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → @IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_256.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_288 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @AlgHom.{0, 0, 0} Rat (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) ec23990_3402_1_18 (ec23990_3402_1_246.{u} C F ec_h0 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_250.{u} C F ec_h0 ec_h1 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_246.{u} C F ec_h0 c)) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_247.{u} C N ec_h2 c)) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_261.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_289 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@Ring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@DivisionRing.toRing.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_240.{u} C F ec_h0 c)))) (@Semiring.toNonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c)))) → @AlgHom.{0, 0, 0} Rat (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@DivisionRing.toRing.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_240.{u} C F ec_h0 c))) (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c))) (ec23990_3402_1_250.{u} C F ec_h0 ec_h1 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_257.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_290 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) ↦ ec23990_3402_1_285.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_278.{u} C N ec_h2 ec_h3 c (ec23990_3402_1_279.{u} C N ec_h2 ec_h3 c g)) i

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_291 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → NonAssocSemiring.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ ec23990_3402_1_275.{u} C N ec_h2 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_292 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (c : C) → NonAssocSemiring.{0} (ec23990_3402_1_2.{u} C F c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (c : C) ↦ ec23990_3402_1_274.{u} C F ec_h0 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_293 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (c : C) → ec23990_3402_1_4.{u} C N c → ec23990_3402_1_4.{u} C N c → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) ↦ ec23990_3402_1_269.{u} C N c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_294 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → Semiring.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ ec23990_3402_1_273.{u} C N ec_h2 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_295 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → ec23990_3402_1_4.{u} C N c → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_282.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_296 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_280.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_297 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_2.{u} C F c → ec23990_3402_1_4.{u} C N c :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_298 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → ec23990_3402_1_2.{u} C F c → ec23990_3402_1_4.{u} C N c :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) ↦ ec23990_3402_1_297.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i g)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_299 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → @AlgHom.{0, 0, 0} Rat (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_2.{u} C F c) (@DivisionRing.toRing.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_240.{u} C F ec_h0 c))) (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c))) (ec23990_3402_1_250.{u} C F ec_h0 ec_h1 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) ↦ ec23990_3402_1_289.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c (ec23990_3402_1_285.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_278.{u} C N ec_h2 ec_h3 c (ec23990_3402_1_279.{u} C N ec_h2 ec_h3 c g)) i)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_300 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → @IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) ↦ ec23990_3402_1_287.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c (ec23990_3402_1_299.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_301 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → @Subgroup.{0} (@AlgEquiv.{0, 0, 0} Rat (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} Rat (@Field.toSemifield.{0} Rat Rat.instField)) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) (@AlgEquiv.aut.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} Rat (@Field.toSemifield.{0} Rat Rat.instField)) (@CommSemiring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Semifield.toCommSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@Field.toSemifield.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c)))) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) ↦ ec23990_3402_1_283.{u} C N ec_h2 ec_h3 c (ec23990_3402_1_300.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_302 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → ec23990_3402_1_4.{u} C N c → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) ↦ ec23990_3402_1_295.{u} C N ec_h2 ec_h3 c (ec23990_3402_1_300.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_303 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) ↦ ec23990_3402_1_276.{u} C N ec_h2 ec_h3 c (ec23990_3402_1_301.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_304 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → @IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) ↦ @IntermediateField.fixedField.{0, 0} Rat Rat.instField (ec23990_3402_1_4.{u} C N c) (ec_h2 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_301.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_305 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → ec23990_3402_1_270.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (x : ec23990_3402_1_270.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c)) ↦ ec23990_3402_1_303.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g x

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_306 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) → (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) → @Subtype.{1} (ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_305.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g) → ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) ↦ @ec23990_3402_1_281.{u} C N ec_h2 ec_h3 c (ec23990_3402_1_305.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_307 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (c : C) → ec23990_3402_1_4.{u} C N c → ec23990_3402_1_4.{u} C N c → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) ↦ ec23990_3402_1_293.{u} C N c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_308 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → Semiring.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ ec23990_3402_1_294.{u} C N ec_h2 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_309 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_310 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → ec23990_3402_1_2.{u} C F c → ec23990_3402_1_4.{u} C N c :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) ↦ ec23990_3402_1_298.{u} C F ec_h0 N ec_h2 ec_h3 c i g

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_311 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) → (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) → @Subtype.{1} (ec23990_3402_1_270.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_305.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g) → ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (j : @Subtype.{1} (ec23990_3402_1_270.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_305.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g)) ↦ ec23990_3402_1_306.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g j

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_312 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (c : C) → ec23990_3402_1_4.{u} C N c → ec23990_3402_1_4.{u} C N c → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (c : C) ↦ ec23990_3402_1_307.{u} C N c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_313 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → Semiring.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ ec23990_3402_1_308.{u} C N ec_h2 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_314 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_309.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_315 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → ec23990_3402_1_2.{u} C F c → ec23990_3402_1_4.{u} C N c :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (x : ec23990_3402_1_2.{u} C F c) ↦ ec23990_3402_1_310.{u} C F ec_h0 N ec_h2 ec_h3 c i g x

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_316 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) → (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) → @Subtype.{1} (ec23990_3402_1_270.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_305.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g) → ec23990_3402_1_243.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_247.{u} C N ec_h2 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_249.{u} C N ec_h2 ec_h3 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (j : @Subtype.{1} (ec23990_3402_1_270.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_305.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g)) ↦ ec23990_3402_1_311.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g j

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_317 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c) → ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → ec23990_3402_1_2.{u} C F c → ec23990_3402_1_4.{u} C N c :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) ↦ ec23990_3402_1_297.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_288.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c (ec23990_3402_1_299.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_318 :
    ∀ (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)), (∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) → ∀ (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)), @Exists.{1} (ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_274.{u} C F ec_h0 c) (ec23990_3402_1_275.{u} C N ec_h2 c)) (ec23990_3402_1_267.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h5 : ∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) (c : C) (i : @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) ↦ @Exists.intro.{1} (ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_274.{u} C F ec_h0 c) (ec23990_3402_1_275.{u} C N ec_h2 c)) (ec23990_3402_1_267.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c) (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i) (@And.intro (∀ (g h : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (x : ec23990_3402_1_2.{u} C F c), ec23990_3402_1_269.{u} C N c (ec23990_3402_1_284.{u} C N ec_h2 ec_h3 c g (ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i h) x)) (ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i (@HMul.hMul.{0, 0, 0} (ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (@instHMul.{0} (ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (@MulOne.toMul.{0} (ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (@MulOneClass.toMulOne.{0} (ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (@Monoid.toMulOneClass.{0} (ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (@DivInvMonoid.toMonoid.{0} (ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (@Group.toDivInvMonoid.{0} (ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_239.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_280.{u} C N ec_h2 ec_h3 c)))))))) g h)) x)) (And (∀ (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (q : Rat), ec23990_3402_1_269.{u} C N c (ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i g) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} Rat (ec23990_3402_1_2.{u} C F c) ec23990_3402_1_42 (ec23990_3402_1_274.{u} C F ec_h0 c)) Rat (fun (x : Rat) ↦ ec23990_3402_1_2.{u} C F c) (@RingHom.instFunLike.{0, 0} Rat (ec23990_3402_1_2.{u} C F c) ec23990_3402_1_42 (ec23990_3402_1_274.{u} C F ec_h0 c)) (@Rat.castHom.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_272.{u} C F ec_h0 c) (ec23990_3402_1_17.{u} C F ec_h0 ec_h1 c)) q)) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) ec23990_3402_1_42 (ec23990_3402_1_275.{u} C N ec_h2 c)) Rat (fun (x : Rat) ↦ ec23990_3402_1_4.{u} C N c) (@RingHom.instFunLike.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) ec23990_3402_1_42 (ec23990_3402_1_275.{u} C N ec_h2 c)) (@Rat.castHom.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_271.{u} C N ec_h2 c) (ec23990_3402_1_22.{u} C N ec_h2 ec_h3 c)) q)) (∀ (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (z : ec23990_3402_1_4.{u} C N c), (∀ (j : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)), (∀ (x : ec23990_3402_1_2.{u} C F c), ec23990_3402_1_269.{u} C N c (ec23990_3402_1_284.{u} C N ec_h2 ec_h3 c j (ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i g) x)) (ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i g) x)) → ec23990_3402_1_269.{u} C N c (ec23990_3402_1_284.{u} C N ec_h2 ec_h3 c j z) z) → ec23990_3402_1_236.{u} C F c fun (y : ec23990_3402_1_2.{u} C F c) ↦ ec23990_3402_1_269.{u} C N c (ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i g) y) z)) (fun (x x_1 : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (x_2 : ec23990_3402_1_2.{u} C F c) ↦ @ec23990_3402_1_268.{u} C N c (ec23990_3402_1_284.{u} C N ec_h2 ec_h3 c x (ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i x_1) x_2))) (@And.intro (∀ (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (q : Rat), ec23990_3402_1_269.{u} C N c (ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i g) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} Rat (ec23990_3402_1_2.{u} C F c) ec23990_3402_1_42 (ec23990_3402_1_274.{u} C F ec_h0 c)) Rat (fun (x : Rat) ↦ ec23990_3402_1_2.{u} C F c) (@RingHom.instFunLike.{0, 0} Rat (ec23990_3402_1_2.{u} C F c) ec23990_3402_1_42 (ec23990_3402_1_274.{u} C F ec_h0 c)) (@Rat.castHom.{0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_272.{u} C F ec_h0 c) (ec23990_3402_1_17.{u} C F ec_h0 ec_h1 c)) q)) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) ec23990_3402_1_42 (ec23990_3402_1_275.{u} C N ec_h2 c)) Rat (fun (x : Rat) ↦ ec23990_3402_1_4.{u} C N c) (@RingHom.instFunLike.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) ec23990_3402_1_42 (ec23990_3402_1_275.{u} C N ec_h2 c)) (@Rat.castHom.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_271.{u} C N ec_h2 c) (ec23990_3402_1_22.{u} C N ec_h2 ec_h3 c)) q)) (∀ (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (z : ec23990_3402_1_4.{u} C N c), (∀ (j : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)), (∀ (x : ec23990_3402_1_2.{u} C F c), ec23990_3402_1_269.{u} C N c (ec23990_3402_1_284.{u} C N ec_h2 ec_h3 c j (ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i g) x)) (ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i g) x)) → ec23990_3402_1_269.{u} C N c (ec23990_3402_1_284.{u} C N ec_h2 ec_h3 c j z) z) → ec23990_3402_1_236.{u} C F c fun (y : ec23990_3402_1_2.{u} C F c) ↦ ec23990_3402_1_269.{u} C N c (ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i g) y) z) (fun (x : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (x_1 : Rat) ↦ @map_ratCast.{0, 0, 0} (@RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_292.{u} C F ec_h0 c) (ec23990_3402_1_291.{u} C N ec_h2 c)) (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_255.{u} C F ec_h0 N ec_h2 c) (ec23990_3402_1_272.{u} C F ec_h0 c) (ec23990_3402_1_271.{u} C N ec_h2 c) (@RingHom.instRingHomClass.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_292.{u} C F ec_h0 c) (ec23990_3402_1_291.{u} C N ec_h2 c)) (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i x) x_1) fun (g : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)) (z : ec23990_3402_1_4.{u} C N c) (h : ∀ (j : ec23990_3402_1_270.{u} C N c Rat.commSemiring (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_273.{u} C N ec_h2 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_277.{u} C N ec_h2 ec_h3 c)), (∀ (x : ec23990_3402_1_2.{u} C F c), ec23990_3402_1_269.{u} C N c (ec23990_3402_1_284.{u} C N ec_h2 ec_h3 c j (ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i g) x)) (ec23990_3402_1_286.{u} C F ec_h0 N ec_h2 c (ec23990_3402_1_290.{u} C F ec_h0 N ec_h2 ec_h3 c i g) x)) → ec23990_3402_1_269.{u} C N c (ec23990_3402_1_284.{u} C N ec_h2 ec_h3 c j z) z) ↦ @id.{0} (ec23990_3402_1_236.{u} C F c fun (y : ec23990_3402_1_2.{u} C F c) ↦ ec23990_3402_1_293.{u} C N c (ec23990_3402_1_298.{u} C F ec_h0 N ec_h2 ec_h3 c i g y) z) (@Eq.mpr.{0} (ec23990_3402_1_302.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g z) (ec23990_3402_1_295.{u} C N ec_h2 ec_h3 c (ec23990_3402_1_304.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g) z) (@id.{0} (@Eq.{1} Prop (ec23990_3402_1_302.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g z) (ec23990_3402_1_295.{u} C N ec_h2 ec_h3 c (ec23990_3402_1_304.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g) z)) (@congrArg.{1, 1} (@IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c)) Prop (ec23990_3402_1_300.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g) (ec23990_3402_1_304.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g) (fun (_a : @IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c)) ↦ ec23990_3402_1_295.{u} C N ec_h2 ec_h3 c _a z) (@Eq.symm.{1} (@IntermediateField.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.instField (ec_h2 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_304.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g) (ec23990_3402_1_300.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g) (@IsGalois.fixedField_fixingSubgroup.{0, 0} Rat Rat.instField (ec23990_3402_1_4.{u} C N c) (ec_h2 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_300.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g) (@NumberField.to_finiteDimensional.{0} (ec23990_3402_1_4.{u} C N c) (ec_h2 c) (ec_h3 c)) (ec_h5 c))))) fun (j : @Subtype.{1} (ec23990_3402_1_270.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_294.{u} C N ec_h2 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_296.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_305.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g)) ↦ h (ec23990_3402_1_311.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g j) fun (x : ec23990_3402_1_2.{u} C F c) ↦ @Iff.mp (ec23990_3402_1_303.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g (ec23990_3402_1_316.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g j)) (∀ (x : ec23990_3402_1_4.{u} C N c), ec23990_3402_1_302.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g x → ec23990_3402_1_312.{u} C N c (@DFunLike.coe.{1, 1, 1} (ec23990_3402_1_270.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_313.{u} C N ec_h2 c) (ec23990_3402_1_313.{u} C N ec_h2 c) (ec23990_3402_1_314.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_314.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_242.{u} C N c) (ec23990_3402_1_244.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_313.{u} C N ec_h2 c) (ec23990_3402_1_313.{u} C N ec_h2 c) (ec23990_3402_1_314.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_314.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_316.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g j) x) x) (@IntermediateField.mem_fixingSubgroup_iff.{0, 0} Rat Rat.instField (ec23990_3402_1_4.{u} C N c) (ec_h2 c) (ec23990_3402_1_314.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_300.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g) (ec23990_3402_1_316.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g j)) (@Subtype.property.{1} (ec23990_3402_1_270.{u} C N c ec23990_3402_1_18 (ec23990_3402_1_313.{u} C N ec_h2 c) (ec23990_3402_1_313.{u} C N ec_h2 c) (ec23990_3402_1_314.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_314.{u} C N ec_h2 ec_h3 c)) (ec23990_3402_1_305.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g) j) (ec23990_3402_1_315.{u} C F ec_h0 N ec_h2 ec_h3 c i g x) (@Exists.intro.{1} (ec23990_3402_1_2.{u} C F c) (fun (y : ec23990_3402_1_2.{u} C F c) ↦ ec23990_3402_1_312.{u} C N c (ec23990_3402_1_317.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g y) (ec23990_3402_1_315.{u} C F ec_h0 N ec_h2 ec_h3 c i g x)) x (@ec23990_3402_1_268.{u} C N c (ec23990_3402_1_317.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c i g x))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_319 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (c : C) → Semiring.{0} (ec23990_3402_1_4.{u} C N c) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (c : C) ↦ ec23990_3402_1_247.{u} C N ec_h2 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_320 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (c : C) → @Algebra.{0, 0} Rat (ec23990_3402_1_4.{u} C N c) Rat.commSemiring (@Ring.toSemiring.{0} (ec23990_3402_1_4.{u} C N c) (@DivisionRing.toRing.{0} (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_241.{u} C N ec_h2 c))) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (c : C) ↦ ec23990_3402_1_248.{u} C N ec_h2 ec_h3 c

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
theorem ec23990_3402_1_321 :
    ∀ (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)), @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2 → (∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) → ∀ (c : C), @Exists.{1} (ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_319.{u} C N ec_h2 c) (ec23990_3402_1_319.{u} C N ec_h2 c) (ec23990_3402_1_320.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_320.{u} C N ec_h2 ec_h3 c) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (ec23990_3402_1_267.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (ec_h5 : ∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) (c : C) ↦ @Nonempty.casesOn.{1} (@RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (fun (x : Nonempty.{1} (@RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c))) ↦ @Exists.{1} (ec23990_3402_1_243.{u} C N c Rat.commSemiring (ec23990_3402_1_319.{u} C N ec_h2 c) (ec23990_3402_1_319.{u} C N ec_h2 c) (ec23990_3402_1_320.{u} C N ec_h2 ec_h3 c) (ec23990_3402_1_320.{u} C N ec_h2 ec_h3 c) → @RingHom.{0, 0} (ec23990_3402_1_2.{u} C F c) (ec23990_3402_1_4.{u} C N c) (ec23990_3402_1_251.{u} C F ec_h0 c) (ec23990_3402_1_252.{u} C N ec_h2 c)) (ec23990_3402_1_267.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 c)) (@OAI.NumberTheory.EffectiveVojta.Embeds.nonempty.{u} C F ec_h0 N ec_h2 ec_h4 c) (ec23990_3402_1_318.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h5 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_322 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{u} C (ec23990_3402_1_221.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4)) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c) (ec_h0 c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (ec_h5 : ∀ (c : C), @IsGalois.{0, 0} Rat Rat.instField (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (@DivisionRing.toRatAlgebra.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (@Field.toDivisionRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (@NumberField.to_charZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c) (ec_h3 c)))) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{u} C (ec23990_3402_1_221.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4) (ec23990_3402_1_321.{u} C F ec_h0 ec_h1 N ec_h2 ec_h3 ec_h4 ec_h5)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_323 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C A c)) → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M A) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_324 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → {K : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c)) → {L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst_1 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → (inst_2 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C K inst L inst_1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M K inst L inst_1 inst_2 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M K → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M L :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.apply.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_325 :
    (C : Type u) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → OAI.NumberTheory.EffectiveVojta.Fam.{u} C → Type :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_326 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → One.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C A c)) → One.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M A) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOneTyOfTy.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_327 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (K : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c)) → (inst_1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C K c) (inst c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) K inst (@OAI.NumberTheory.EffectiveVojta.instEmbedsRat.{u} C K inst inst_1) :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ratHom.{u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_328 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @Eq.{1} (ec23990_3402_1_325.{u} C M N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_329 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (ec23990_3402_1_325.{u} C M F → Prop) → Prop :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @Exists.{1} (ec23990_3402_1_325.{u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_330 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → (x : Nat) → OfNat.{0} (ec23990_3402_1_325.{u} C M N) x → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @OfNat.ofNat.{0} (ec23990_3402_1_325.{u} C M N)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_331 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{u} C :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) ↦ ec23990_3402_1_21.{u} C N ec_h2 ec_h3

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_332 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → SMul.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Transfer.Galois.gal.{u} C N ec_h2 ec_h3)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_19.{u} C N ec_h2 ec_h3 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_333 :
    (C : Type u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → {L : OAI.NumberTheory.EffectiveVojta.Fam.{u} C} → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C L c)) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) (fun (c : C) ↦ Rat.instField) L inst inst_1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M L :=
  fun (C : Type u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_324.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.rat.{u} C) fun (c : C) ↦ Rat.instField

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_334 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.{u} C M F ec_h0 N ec_h2 ec_h4 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M N :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @ec23990_3402_1_324.{u} C M F ec_h0 N ec_h2 ec_h4

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_335 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @Eq.{1} (ec23990_3402_1_325.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_336 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_323.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_191.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_337 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → Inv.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instInvTyOfTy.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_188.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_338 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → One.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3)) :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_326.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_187.{u} C N ec_h2 ec_h3)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_339 :
    (C : Type u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{u} C (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{u} C M (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4) :=
  fun (C : Type u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C F c)) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (ec_h4 : @OAI.NumberTheory.EffectiveVojta.Embeds.{u} C F ec_h0 N ec_h2) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.app.{u} C M (ec23990_3402_1_331.{u} C N ec_h2 ec_h3) (ec23990_3402_1_37.{u} C F ec_h0 N ec_h2 ec_h4)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_340 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_330.{u} C N M (nat_lit 0) (@Zero.toOfNat0.{0} (ec23990_3402_1_325.{u} C M N) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy.{u} C M N (ec23990_3402_1_117.{u} C N ec_h2)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_341 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ ec23990_3402_1_330.{u} C N M (nat_lit 1) (@One.toOfNat1.{0} (ec23990_3402_1_325.{u} C M N) (ec23990_3402_1_326.{u} C M N (ec23990_3402_1_114.{u} C N ec_h2)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_342 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @HMul.hMul.{0, 0, 0} (ec23990_3402_1_325.{u} C M N) (ec23990_3402_1_325.{u} C M N) (ec23990_3402_1_325.{u} C M N) (@instHMul.{0} (ec23990_3402_1_325.{u} C M N) (ec23990_3402_1_323.{u} C M N (ec23990_3402_1_115.{u} C N ec_h2)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_343 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N → ec23990_3402_1_325.{u} C M N :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) ↦ @HAdd.hAdd.{0, 0, 0} (ec23990_3402_1_325.{u} C M N) (ec23990_3402_1_325.{u} C M N) (ec23990_3402_1_325.{u} C M N) (@instHAdd.{0} (ec23990_3402_1_325.{u} C M N) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAddTyOfTy.{u} C M N (ec23990_3402_1_119.{u} C N ec_h2)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N] in
@[reducible] noncomputable def ec23990_3402_1_344 :
    (C : Type u) → (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) → (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) → OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C → Nat → Prop :=
  fun (C : Type u) (N : OAI.NumberTheory.EffectiveVojta.Fam.{u} C) (ec_h2 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c)) (ec_h3 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{u} C N c) (ec_h2 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{u} C) (n : Nat) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instLENat) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.degree.{u} C M N ec_h2 ec_h3) (@Nat.cast.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.N.{u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNatCastTyOfTy.{u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.nat.{u} C) fun (c : C) ↦ instNatCastNat) n)

end Galois

end OAI.NumberTheory.EffectiveVojta.Transfer
end
end
end


