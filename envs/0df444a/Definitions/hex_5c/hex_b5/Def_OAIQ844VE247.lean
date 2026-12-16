-- Prove2me | Definitions.hex_5c.hex_b5.Def_OAIQ844VE247
-- name    : OAIQ844VE247
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:07:38.553048+00:00
-- url     : https://prove2.me/theorems/5cb5bb6b-12ba-5917-9045-2d45924337a4
-- title:
--   Definitions bundle OAIQ844VE247 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 388 declarations of OpenAI's Lean: 361 definitions, 1 inductive type or structure and 26 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Algorithm.violations`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1646_1_511`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_100`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_101`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_102`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_104`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_106`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_107`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_108`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_110`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_112`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_116`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_117`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_119`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_120`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_121`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_122`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_123`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_124`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_125`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_127`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_128`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_129`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_130`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_131`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_132`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_133`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_136`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_151`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_153`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_154`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_155`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_156`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_157`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_158`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_159`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_160`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_162`, `OAI.NumberTheory.Transcendence.Effective.ec91050_1404_1_164` and 322 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_Algorithm_Violation`, `EffectiveVojta_Geometry_HeightCosts`, `EffectiveVojta_Geometry_JacobianInequality`, `EffectiveVojta_HerbrandSearch_Computability`, `EffectiveVojta_Jacobian_ChartCertificate`, `Transcendence_Eff_Finsupp`, `Transcendence_ModSh_TensorOperations`, `Transcendence_RingSh_Restriction`, `Vojta_Comparison_Variety`, `Vojta_Geometry_Comparison_VolumeCriterion`, `Vojta_Geometry_Comparison_VolumeGrowth`, `Vojta_Geometry_LineBundle_InvertibleSheaves`, `Vojta_Geometry_Logarithmic_BundleProperties`.
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE228`, `OAIQ844VE229`, `OAIQ844VE230` and `OAIQ844VE234` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE261`, `OAIQ844VE262`, `OAIQ844VE263` and `OAIQ844VE272`; the statements `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_congrTest_s844`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_eqTest_s844`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_feasible_s844`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal_s844`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_imp_s844`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_laws_s844` and `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_truthTest_s844`.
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
import Mathlib.Algebra.Category.Ring.Basic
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
import Mathlib.Data.Real.Basic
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
import Mathlib.FieldTheory.Perfect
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
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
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
import Definitions.hex_6d.hex_27.Def_OAIQ844VE228
import Definitions.hex_36.hex_97.Def_OAIQ844VE229
import Definitions.hex_fc.hex_91.Def_OAIQ844VE230
import Definitions.hex_5f.hex_e2.Def_OAIQ844VE234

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
@[reducible] noncomputable def ec91050_1404_1_49.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ @AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_50.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} (List.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ @OAI.NumberTheory.Transcendence.Effective.repList.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) (ec91050_1404_1_48.{ec_u_3, ec_u_4} ι M h h_1)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_51.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (x : @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h))))) ↦ @OAI.NumberTheory.Transcendence.Effective.splitOnE.{max (ec_u_3 + 1) (ec_u_4 + 1)} (@Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_1404_1_49.{ec_u_4} M h)) x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_52.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max ec_u_3 ec_u_4) + 1} (List.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M)) (ec91050_1404_1_50.{ec_u_3, ec_u_4} ι M h h_1)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_54.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_3 + 1) (ec_u_4 + 1)} (List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (ec91050_1404_1_50.{ec_u_3, ec_u_4} ι M h h_1)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_55.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{max (ec_u_3 + 1) (ec_u_4 + 1)} (List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (ec91050_1404_1_50.{ec_u_3, ec_u_4} ι M h h_1)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_57.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (fst : Nat) → Prod.{ec_u_3, ec_u_4} (Fin fst → ι) (@Finsupp.{0, ec_u_4} (Fin fst) M (ec91050_1404_1_49.{ec_u_4} M h)) → @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ @Sigma.mk.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_59.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ @Sigma.fst.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_60.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) self)) M (ec91050_1404_1_49.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ @Sigma.snd.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_67.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → List.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ ec91050_1404_1_46.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_68.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → Prod.{ec_u_3, ec_u_4} ι M → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ ec91050_1404_1_41.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_69.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_1404_1_44.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_70.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (as : List.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (@List.length.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) as) → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ ec91050_1404_1_45.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_71.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → ι → M → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ ec91050_1404_1_42.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_72 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_73.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → Prod.{ec_u_3, ec_u_4} ι M → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ ec91050_1404_1_43.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_74.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_49.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_78 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec91050_1404_1_72 token)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_80.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) self)) M (ec91050_1404_1_49.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_60.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_82.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (fst : Nat) → Prod.{ec_u_3, ec_u_4} (Fin fst → ι) (@Finsupp.{0, ec_u_4} (Fin fst) M (ec91050_1404_1_49.{ec_u_4} M h)) → @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_57.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_83.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_59.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_84.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_1404_1_54.{ec_u_3, ec_u_4} ι M h h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_85.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (x : @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h))))) ↦ ec91050_1404_1_51.{ec_u_3, ec_u_4} ι M h x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_86.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_4 + 1) (ec_u_3 + 1)} (Prod.{ec_u_3, ec_u_4} ι M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_1404_1_48.{ec_u_3, ec_u_4} ι M h h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_87.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_1404_1_52.{ec_u_3, ec_u_4} ι M h h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_96.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → Prod.{ec_u_3, ec_u_4} ι M → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ ec91050_1404_1_68.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_97.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → ι → M → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ ec91050_1404_1_71.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_98.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → Prod.{ec_u_3, ec_u_4} ι M → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ ec91050_1404_1_73.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_99.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_1404_1_69.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_100.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_74.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_101.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_67.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_102.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_83.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_104.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) self)) M (ec91050_1404_1_49.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_80.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_106.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (@List.length.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) l) → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_70.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_107.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ OAI.NumberTheory.Transcendence.Effective.repFin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_108.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_4 + 1) (ec_u_3 + 1)} (Prod.{ec_u_3, ec_u_4} ι M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_1404_1_86.{ec_u_3, ec_u_4} ι M h h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_110.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_84.{ec_u_3, ec_u_4} ι M h h_1 l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_112.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_87.{ec_u_3, ec_u_4} ι M h h_1 l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_116.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → M → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ @Prod.mk.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_117.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_119.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → Prod.{ec_u_3, ec_u_4} ι M) → List.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ @List.ofFn.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_120.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Prod.{ec_u_3, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → ι) (@Finsupp.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M (ec91050_1404_1_49.{ec_u_4} M h)) → @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_82.{ec_u_3, ec_u_4} ι M h (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_121.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_106.{ec_u_3, ec_u_4} ι M l x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_122.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) (ec91050_1404_1_107.{ec_u_3, ec_u_4} ι M l)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_123.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M) → List.{ec_u_4} (Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ @List.ofFn.{ec_u_4} (Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M) (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_124.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} (Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ @OAI.NumberTheory.Transcendence.Effective.repProd.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M (ec91050_1404_1_107.{ec_u_3, ec_u_4} ι M l) h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_125.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (i : Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_96.{ec_u_3, ec_u_4} ι M (ec91050_1404_1_106.{ec_u_3, ec_u_4} ι M l i)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_127.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} (List.{ec_u_4} (Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ @OAI.NumberTheory.Transcendence.Effective.repList.{ec_u_4} (Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M) (ec91050_1404_1_124.{ec_u_3, ec_u_4} ι M h l)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_128.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (i : Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_116.{ec_u_3, ec_u_4} ι M l i (ec91050_1404_1_98.{ec_u_3, ec_u_4} ι M (ec91050_1404_1_106.{ec_u_3, ec_u_4} ι M l i))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_129.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_4 + 1} (Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M) (ec91050_1404_1_124.{ec_u_3, ec_u_4} ι M h l)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_130.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_3} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) (fun (a : Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) ↦ ι) (ec91050_1404_1_107.{ec_u_3, ec_u_4} ι M l) fun (x : Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) ↦ h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_131.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → @Finsupp.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M (ec91050_1404_1_100.{ec_u_4} M h) → Prod.{ec_u_3, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → ι) (@Finsupp.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M (ec91050_1404_1_100.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ @Prod.mk.{ec_u_3, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → ι) (@Finsupp.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M (ec91050_1404_1_100.{ec_u_4} M h)) (ec91050_1404_1_125.{ec_u_3, ec_u_4} ι M l)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_132.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → List.{ec_u_4} (Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_123.{ec_u_3, ec_u_4} ι M l (ec91050_1404_1_128.{ec_u_3, ec_u_4} ι M l)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_133.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) (fun (a : Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) ↦ Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M) (ec91050_1404_1_107.{ec_u_3, ec_u_4} ι M l) fun (x : Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_124.{ec_u_3, ec_u_4} ι M h l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_136.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_4 + 1} (List.{ec_u_4} (Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M)) (ec91050_1404_1_127.{ec_u_3, ec_u_4} ι M h l) (ec91050_1404_1_132.{ec_u_3, ec_u_4} ι M l)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_151.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_106.{ec_u_3, ec_u_4} ι M l x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_153.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_1404_1_99.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_154.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → Prod.{ec_u_3, ec_u_4} ι M → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ ec91050_1404_1_96.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_155.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → Prod.{ec_u_3, ec_u_4} ι M → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ ec91050_1404_1_98.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_156.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_100.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_157 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_1404_1_78 token token_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_158 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec91050_1404_1_157 token token_1)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_159.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_102.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_160.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → M → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_116.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_162.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_125.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_164.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (@List.length.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) l) → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_106.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_165.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_122.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_166.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_128.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_168.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_107.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_169.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_117.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_170.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_173.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_130.{ec_u_3, ec_u_4} ι M h l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_174.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_136.{ec_u_3, ec_u_4} ι M h l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_176.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} (Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_124.{ec_u_3, ec_u_4} ι M h l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_177.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_4 + 1) (ec_u_3 + 1)} (Prod.{ec_u_3, ec_u_4} ι M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_1404_1_108.{ec_u_3, ec_u_4} ι M h h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_179.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_129.{ec_u_3, ec_u_4} ι M h l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_180.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_133.{ec_u_3, ec_u_4} ι M h l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_186.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_112.{ec_u_3, ec_u_4} ι M h h_1 l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_192.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_156.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_194.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → Prod.{ec_u_3, ec_u_4} ι M → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ ec91050_1404_1_154.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_195.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_156.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_196.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → Prod.{ec_u_3, ec_u_4} ι M → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) ↦ ec91050_1404_1_155.{ec_u_3, ec_u_4} ι M

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_199 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_1404_1_157 token token_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_200.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_1404_1_153.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_201 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_1404_1_158 token token_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_202.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (@List.length.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) l) → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_164.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_203.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_165.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_204.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_169.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_205.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_170.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_206.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_168.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_207.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_159.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_208.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_166.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_209.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_162.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_210.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → M → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_160.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_211.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_179.{ec_u_3, ec_u_4} ι M h l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_213.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} (Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_176.{ec_u_3, ec_u_4} ι M h l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_214.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_180.{ec_u_3, ec_u_4} ι M h l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_215.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_4 + 1) (ec_u_3 + 1)} (Prod.{ec_u_3, ec_u_4} ι M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_1404_1_177.{ec_u_3, ec_u_4} ι M h h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_216.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_173.{ec_u_3, ec_u_4} ι M h l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_217.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_174.{ec_u_3, ec_u_4} ι M h l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_220.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_186.{ec_u_3, ec_u_4} ι M h h_1 l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_226.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_195.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_227.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (d : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_195.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) d) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) d)) M (ec91050_1404_1_49.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (d : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_195.{ec_u_4} M h))) ↦ ec91050_1404_1_104.{ec_u_3, ec_u_4} ι M h d

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_228.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_1404_1_195.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_229.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (d : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_195.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) d) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_49.{ec_u_4} M h))) d)) M (ec91050_1404_1_49.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (d : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_1404_1_195.{ec_u_4} M h))) ↦ ec91050_1404_1_104.{ec_u_3, ec_u_4} ι M h d

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_230 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_1404_1_201 token token_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_231.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (@List.length.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) l) → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_202.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_232.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_4 + 1) (ec_u_3 + 1)} (Prod.{ec_u_3, ec_u_4} ι M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_1404_1_215.{ec_u_3, ec_u_4} ι M h h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_233.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_231.{ec_u_3, ec_u_4} ι M l x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_234.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_203.{ec_u_3, ec_u_4} ι M l x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_235.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_220.{ec_u_3, ec_u_4} ι M h h_1 l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_236.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_200.{ec_u_3} ι h (ec91050_1404_1_194.{ec_u_3, ec_u_4} ι M (ec91050_1404_1_233.{ec_u_3, ec_u_4} ι M l x))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_237 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_1404_1_230 token token_1 token_2

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_239.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_233.{ec_u_3, ec_u_4} ι M l x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_240.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_234.{ec_u_3, ec_u_4} ι M l x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_241.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_4 + 1) (ec_u_3 + 1)} (Prod.{ec_u_3, ec_u_4} ι M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_1404_1_232.{ec_u_3, ec_u_4} ι M h h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_242.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_235.{ec_u_3, ec_u_4} ι M h h_1 l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_243 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_1404_1_201 token token_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_244.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_206.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_245.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (@List.length.{max ec_u_3 ec_u_4} (Prod.{ec_u_3, ec_u_4} ι M) l) → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_202.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_246.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_245.{ec_u_3, ec_u_4} ι M l x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_247.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_203.{ec_u_3, ec_u_4} ι M l x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_248.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_4 + 1) (ec_u_3 + 1)} (Prod.{ec_u_3, ec_u_4} ι M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_1404_1_215.{ec_u_3, ec_u_4} ι M h h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_249.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → M → Prod.{0, ec_u_4} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_210.{ec_u_3, ec_u_4} ι M l x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_250.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_220.{ec_u_3, ec_u_4} ι M h h_1 l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_251.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_196.{ec_u_3, ec_u_4} ι M (ec91050_1404_1_246.{ec_u_3, ec_u_4} ι M l x)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_252.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_4 + 1} M h (ec91050_1404_1_251.{ec_u_3, ec_u_4} ι M l x)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_253.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_211.{ec_u_3, ec_u_4} ι M h l (ec91050_1404_1_249.{ec_u_3, ec_u_4} ι M l x (ec91050_1404_1_251.{ec_u_3, ec_u_4} ι M l x))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_254 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_1404_1_243 token token_1 token_2

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_255.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_1404_1_101.{ec_u_3, ec_u_4} ι M l)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_244.{ec_u_3, ec_u_4} ι M l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_256.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → Prod.{ec_u_3, ec_u_4} ι M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_246.{ec_u_3, ec_u_4} ι M l x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_257.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_4 + 1) (ec_u_3 + 1)} (Prod.{ec_u_3, ec_u_4} ι M) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_1404_1_248.{ec_u_3, ec_u_4} ι M h h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_258.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_247.{ec_u_3, ec_u_4} ι M l x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_260.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) → Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) (x : Fin (ec91050_1404_1_205.{ec_u_3, ec_u_4} ι M l)) ↦ ec91050_1404_1_252.{ec_u_3, ec_u_4} ι M h l x

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_1404_1_261.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (l : List.{max ec_u_4 ec_u_3} (Prod.{ec_u_3, ec_u_4} ι M)) ↦ ec91050_1404_1_250.{ec_u_3, ec_u_4} ι M h h_1 l

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_0 :
    OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} OAI.NumberTheory.Transcendence.Effective.ETask OAI.NumberTheory.Transcendence.Effective.repTask

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_1 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_2 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_3 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec91050_2532_1_2

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_4 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) OAI.NumberTheory.Transcendence.Effective.EProg.here

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_5 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec91050_2532_1_3

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_6 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec91050_2532_1_5

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_7 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec91050_2532_1_6

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_8 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Nat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.decEqE.{0} (Fin n) (OAI.NumberTheory.Transcendence.Effective.repFin n)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_9 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eInput.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.listAll.{0} (Fin n) (OAI.NumberTheory.Transcendence.Effective.repFin n)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_15 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll.{0} α inst) (@OAI.NumberTheory.Transcendence.Effective.enumerate.{1} α inst)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_18 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Prop fun (q : Prop) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (OAI.NumberTheory.Transcendence.Effective.semi p) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eAll.{0} p fun (x : p) ↦ OAI.NumberTheory.Transcendence.Effective.semi q) (OAI.NumberTheory.Transcendence.Effective.semi (And p q)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_20 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (α → Prop) fun (p : α → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll.{0} α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{1} α inst fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.semi (p x)) (OAI.NumberTheory.Transcendence.Effective.semi (∀ (x : α), p x)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_22 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (α → Prop) fun (p : α → Prop) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate.{1} α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{1} α inst fun (x : α) ↦ OAI.NumberTheory.Transcendence.Effective.semi (p x)) (OAI.NumberTheory.Transcendence.Effective.semi (@Exists.{1} α fun (x : α) ↦ p x)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_24 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate.{1} α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate.{1} β inst_1) (@OAI.NumberTheory.Transcendence.Effective.enumerate.{1} (Sum.{0, 0} α β) (@OAI.NumberTheory.Transcendence.Effective.repSum.{0, 0} α β inst inst_1)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_26 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll.{0} α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.listAll.{0} β inst_1) (@OAI.NumberTheory.Transcendence.Effective.listAll.{0} (Sum.{0, 0} α β) (@OAI.NumberTheory.Transcendence.Effective.repSum.{0, 0} α β inst inst_1)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_27 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.decEqE.{0} α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.decEqE.{0} β inst_1) (@OAI.NumberTheory.Transcendence.Effective.decEqE.{0} (Sum.{0, 0} α β) (@OAI.NumberTheory.Transcendence.Effective.repSum.{0, 0} α β inst inst_1)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_33 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (β → Sum.{0, 0} α β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} β (fun (val : β) ↦ Sum.{0, 0} α β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repSum.{0, 0} α β inst inst_1) (@Sum.inr.{0, 0} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_34 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (α → Sum.{0, 0} α β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α (fun (val : α) ↦ Sum.{0, 0} α β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repSum.{0, 0} α β inst inst_1) (@Sum.inl.{0, 0} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_37.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 2} (Type ec_u_3) fun (α : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 2} (Type ec_u_4) fun (β : Type ec_u_4) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_3 + 1) (ec_u_4 + 1)} (Prod.{ec_u_3, ec_u_4} α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_3 + 1) (ec_u_4 + 1), ec_u_3} (Prod.{ec_u_3, ec_u_4} α β) (fun (self : Prod.{ec_u_3, ec_u_4} α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd.{ec_u_3, ec_u_4} α β inst inst_1) fun (x : Prod.{ec_u_3, ec_u_4} α β) ↦ inst) (@Prod.fst.{ec_u_3, ec_u_4} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_38.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 2} (Type ec_u_3) fun (α : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 2} (Type ec_u_4) fun (β : Type ec_u_4) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_4 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_3 + 1) (ec_u_4 + 1)} (Prod.{ec_u_3, ec_u_4} α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_3 + 1) (ec_u_4 + 1), ec_u_4} (Prod.{ec_u_3, ec_u_4} α β) (fun (self : Prod.{ec_u_3, ec_u_4} α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd.{ec_u_3, ec_u_4} α β inst inst_1) fun (x : Prod.{ec_u_3, ec_u_4} α β) ↦ inst_1) (@Prod.snd.{ec_u_3, ec_u_4} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_43 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} (α → Type) fun (β : α → Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((a : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (β a)) fun [inst_1 : (a : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (β a)] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.finData.{0} α inst) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{1} α inst fun (a : α) ↦ @OAI.NumberTheory.Transcendence.Effective.enumerate.{1} (β a) (inst_1 a)) (@OAI.NumberTheory.Transcendence.Effective.enumerate.{1} ((a : α) → β a) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} α β inst inst_1)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_45.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 2} (α → Type (max ec_u_3 ec_u_4)) fun (β : α → Type (max ec_u_3 ec_u_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 1} ((x : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} (β x)) fun [inst_1 : (x : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} (β x)] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max ec_u_3 ec_u_4) + 1} (@Sigma.{0, max ec_u_3 ec_u_4} α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_3 ec_u_4) + 1, 0} (@Sigma.{0, max ec_u_3 ec_u_4} α β) (fun (self : @Sigma.{0, max ec_u_3 ec_u_4} α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repSigma.{0, max ec_u_3 ec_u_4} α β inst inst_1) fun (x : @Sigma.{0, max ec_u_3 ec_u_4} α β) ↦ inst) (@Sigma.fst.{0, max ec_u_3 ec_u_4} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_52.{ec_u_3, ec_u_4} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 2} (α → Type (max ec_u_3 ec_u_4)) fun (β : α → Type (max ec_u_3 ec_u_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_3 ec_u_4) + 1} ((x : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} (β x)) fun [inst_1 : (x : α) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_3 ec_u_4) + 1} (β x)] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max ec_u_3 ec_u_4) + 1} ((self : @Sigma.{0, max ec_u_3 ec_u_4} α β) → β (@Sigma.fst.{0, max ec_u_3 ec_u_4} α β self)) (@OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_3 ec_u_4) + 1, max ec_u_3 ec_u_4} (@Sigma.{0, max ec_u_3 ec_u_4} α β) (fun (self : @Sigma.{0, max ec_u_3 ec_u_4} α β) ↦ β (@Sigma.fst.{0, max ec_u_3 ec_u_4} α β self)) (@OAI.NumberTheory.Transcendence.Effective.repSigma.{0, max ec_u_3 ec_u_4} α β inst inst_1) fun (x : @Sigma.{0, max ec_u_3 ec_u_4} α β) ↦ inst_1 (@Sigma.fst.{0, max ec_u_3 ec_u_4} α β x)) (@Sigma.snd.{0, max ec_u_3 ec_u_4} α β)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_58.{ec_u_3} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (α : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (β : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 2} (Type ec_u_3) fun (γ : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (OAI.NumberTheory.Transcendence.Effective.ERep.{1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} γ) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} γ] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_3 + 1} ((α → γ) → (β → γ) → Sum.{0, 0} α β → γ) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_3 + 1, ec_u_3} (α → γ) (fun (f : α → γ) ↦ (β → γ) → Sum.{0, 0} α β → γ) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_3} α (fun (a : α) ↦ γ) inst fun (x : α) ↦ inst_2) fun (x : α → γ) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_3 + 1, ec_u_3} (β → γ) (fun (g : β → γ) ↦ Sum.{0, 0} α β → γ) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_3} β (fun (a : β) ↦ γ) inst_1 fun (x : β) ↦ inst_2) fun (x : β → γ) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_3} (Sum.{0, 0} α β) (fun (a : Sum.{0, 0} α β) ↦ γ) (@OAI.NumberTheory.Transcendence.Effective.repSum.{0, 0} α β inst inst_1) fun (x : Sum.{0, 0} α β) ↦ inst_2) (@Sum.elim.{0, 0, ec_u_3 + 1} α β γ)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_142.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_3 + 1} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_143.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_4 + 1} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_147.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ @AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_152.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ @Sigma.fst.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_153.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ @Sigma.snd.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_160 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_161.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_142.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_162.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_147.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_164.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_143.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_166 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec91050_2532_1_160 token)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_167.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_152.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_168.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_153.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_175 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_166 token token_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_176.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_164.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_178.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_161.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_180.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_162.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_182.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_167.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_183.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_168.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_184 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec91050_2532_1_175 token token_1)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_193.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_176.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_194.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_180.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_195.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_178.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_200.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_182.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_201.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_183.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_202 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_184 token token_1 token_2

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_204 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec91050_2532_1_202 token token_1 token_2)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_216.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_195.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_217.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_194.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_219.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_193.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_220.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_201.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_221.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_200.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_225 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_204 token token_1 token_2 token_3

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_231 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec91050_2532_1_225 token token_1 token_2 token_3)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_237.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_2532_1_180.{ec_u_4} M h) → @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_2532_1_194.{ec_u_4} M h) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (x : @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_2532_1_180.{ec_u_4} M h)) (y : @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_2532_1_194.{ec_u_4} M h)) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Eq.{(max ec_u_4 ec_u_3) + 1} (@Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_2532_1_217.{ec_u_4} M h)) x y)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_240.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_217.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_241.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_219.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_242.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_216.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_246.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_221.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_247.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_220.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_252 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_231 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_255.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_2532_1_180.{ec_u_4} M h) → @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_2532_1_194.{ec_u_4} M h) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (x : @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_2532_1_180.{ec_u_4} M h)) (y : @Finsupp.{ec_u_3, ec_u_4} ι M (ec91050_2532_1_194.{ec_u_4} M h)) ↦ ec91050_2532_1_237.{ec_u_3, ec_u_4} ι M h x y

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_262 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec91050_2532_1_252 token token_1 token_2 token_3 token_4)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_298.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_241.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_299.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_242.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_301.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_240.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_302.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_247.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_305.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_246.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_307.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_302.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_309.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_305.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_316 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_262 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_322 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_252 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_328.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_1 (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_333.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ OAI.NumberTheory.Transcendence.Effective.repFin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_336.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → {β : Type} → {γ : Type ec_u_3} → (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → γ) → (β → γ) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) β → γ :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @Sum.elim.{0, 0, ec_u_3 + 1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_337.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → {β : Type} → {δ : Type ec_u_3} → (β → δ) → (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → β) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → δ :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @Function.comp.{1, 1, ec_u_3 + 1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_339.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → {β : Type} → β → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) β :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @Sum.inr.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_340.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → {β : Type} → {M_1 : Type ec_u_4} → (inst : AddCommMonoid.{ec_u_4} M_1) → (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → β) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M_1 (@AddZero.toZero.{ec_u_4} M_1 (@AddZeroClass.toAddZero.{ec_u_4} M_1 (@AddMonoid.toAddZeroClass.{ec_u_4} M_1 (@AddCommMonoid.toAddMonoid.{ec_u_4} M_1 inst)))) → @Finsupp.{0, ec_u_4} β M_1 (@AddZero.toZero.{ec_u_4} M_1 (@AddZeroClass.toAddZero.{ec_u_4} M_1 (@AddMonoid.toAddZeroClass.{ec_u_4} M_1 (@AddCommMonoid.toAddMonoid.{ec_u_4} M_1 inst)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @Finsupp.mapDomain.{0, 0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_341.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → {β : Type} → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} β → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) β) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.repSum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_342.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → {β : Type} → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) β :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @Sum.inl.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_345.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @Finsupp.mapDomain.{0, ec_u_3, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_352.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.enumerate.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (ec91050_2532_1_333.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_353.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.listAll.{0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (ec91050_2532_1_333.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_357.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @Prod.fst.{ec_u_3, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) (@Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_2532_1_301.{ec_u_4} M h)) (ec91050_2532_1_307.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_358.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_2532_1_301.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @Prod.snd.{ec_u_3, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) (@Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_2532_1_301.{ec_u_4} M h)) (ec91050_2532_1_307.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_359.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_3} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (fun (a : Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) ↦ ι) (ec91050_2532_1_333.{ec_u_3, ec_u_4} ι M h a) fun (x : Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) ↦ h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_363.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_3 + 1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) (ec91050_2532_1_359.{ec_u_3, ec_u_4} ι M h h_1 a) (ec91050_2532_1_357.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_367.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_298.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_368.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_301.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_369.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_299.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_372.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (self : @Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) self)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_302.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_374.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_3 ec_u_4} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_305.{ec_u_3, ec_u_4} ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_377.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_352.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_378.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → {β : Type} → {γ : Type ec_u_3} → (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → γ) → (β → γ) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) β → γ :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @ec91050_2532_1_336.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_379.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_357.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_381.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → {β : Type} → {δ : Type ec_u_3} → (β → δ) → (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → β) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → δ :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @ec91050_2532_1_337.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_382.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → {β : Type} → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} β → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) β) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @ec91050_2532_1_341.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_383.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_345.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_384.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → {β : Type} → {M_1 : Type ec_u_4} → (inst : AddCommMonoid.{ec_u_4} M_1) → (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → β) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M_1 (@AddZero.toZero.{ec_u_4} M_1 (@AddZeroClass.toAddZero.{ec_u_4} M_1 (@AddMonoid.toAddZeroClass.{ec_u_4} M_1 (@AddCommMonoid.toAddMonoid.{ec_u_4} M_1 inst)))) → @Finsupp.{0, ec_u_4} β M_1 (@AddZero.toZero.{ec_u_4} M_1 (@AddZeroClass.toAddZero.{ec_u_4} M_1 (@AddMonoid.toAddZeroClass.{ec_u_4} M_1 (@AddCommMonoid.toAddMonoid.{ec_u_4} M_1 inst)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @ec91050_2532_1_340.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_385.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → {β : Type} → β → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) β :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @ec91050_2532_1_339.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_386.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_2532_1_301.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_358.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_387.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_307.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_388.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_333.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_389.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → {β : Type} → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) β :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ @ec91050_2532_1_342.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_401.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_363.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_404 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_316 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_407.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_359.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_411 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_322 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_429.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_369.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_431.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_368.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_432.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_367.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_437.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_383.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_438.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Nat :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_374.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_439.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_387.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_440.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_379.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_441.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_2532_1_301.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_386.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_442.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_388.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_444.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) b) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) b)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_372.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_445.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_377.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_446.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_1 (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_448 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_404 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_451 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_411 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_454.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ OAI.NumberTheory.Transcendence.Effective.repFin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_457.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_401.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_460.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_407.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_465.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @Finsupp.mapDomain.{0, ec_u_3, ec_u_4} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) ι M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_466.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @ec91050_2532_1_389.{ec_u_3, ec_u_4} ι M h a (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_467.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @ec91050_2532_1_385.{ec_u_3, ec_u_4} ι M h a (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_470.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.listAll.{0} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) (ec91050_2532_1_454.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_471.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.enumerate.{1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) (ec91050_2532_1_454.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_473.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.decEqE.{0} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) (ec91050_2532_1_454.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_475.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @ec91050_2532_1_378.{ec_u_3, ec_u_4} ι M h a (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) ι (ec91050_2532_1_440.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_476.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → FunLike.{ec_u_4 + 1, 1, ec_u_4 + 1} (@Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h)) (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @Finsupp.instFunLike.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_477.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @ec91050_2532_1_382.{ec_u_3, ec_u_4} ι M h a (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) (ec91050_2532_1_442.{ec_u_3, ec_u_4} ι M h a) (ec91050_2532_1_454.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_478.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @Prod.fst.{ec_u_3, ec_u_4} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι) (@Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) M (ec91050_2532_1_431.{ec_u_4} M h)) (ec91050_2532_1_444.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_479.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) M (ec91050_2532_1_431.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @Prod.snd.{ec_u_3, ec_u_4} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι) (@Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) M (ec91050_2532_1_431.{ec_u_4} M h)) (ec91050_2532_1_444.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_480.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_3} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) (fun (a : Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) ↦ ι) (ec91050_2532_1_454.{ec_u_3, ec_u_4} ι M h b) fun (x : Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) ↦ h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_481.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @Finsupp.mapDomain.{0, 0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_482.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @ec91050_2532_1_384.{ec_u_3, ec_u_4} ι M h a (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M h (ec91050_2532_1_466.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_484.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @Finsupp.mapDomain.{0, 0, ec_u_4} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M h (ec91050_2532_1_467.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_485.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_477.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_487.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_482.{ec_u_3, ec_u_4} ι M h a b (ec91050_2532_1_441.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_488.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (ec91050_2532_1_477.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_489.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (ec91050_2532_1_477.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_490.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.decEqE.{0} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (ec91050_2532_1_477.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_491.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.enumerate.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (ec91050_2532_1_477.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_492.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.listAll.{0} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (ec91050_2532_1_477.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_494.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_475.{ec_u_3, ec_u_4} ι M h a b (ec91050_2532_1_478.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_496.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_484.{ec_u_3, ec_u_4} ι M h a b (ec91050_2532_1_479.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_498.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @Finsupp.mapDomain.{0, ec_u_3, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ι M h (ec91050_2532_1_494.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_499.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_3 + 1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι) (ec91050_2532_1_480.{ec_u_3, ec_u_4} ι M h h_1 b) (ec91050_2532_1_478.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_501.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_3} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (fun (a : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ι) (ec91050_2532_1_477.{ec_u_3, ec_u_4} ι M h a b) fun (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ h_1

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_502.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @DFunLike.coe.{ec_u_4 + 1, 1, ec_u_4 + 1} (@Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h)) (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (fun (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ M) (ec91050_2532_1_476.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_503.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @DFunLike.coe.{ec_u_4 + 1, 1, ec_u_4 + 1} (@Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h)) (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (fun (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ M) (ec91050_2532_1_476.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_504.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_4 + 1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (fun (a : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ M) (ec91050_2532_1_477.{ec_u_3, ec_u_4} ι M h a b) fun (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ h_1)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_505.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_437.{ec_u_3, ec_u_4} ι M h a (@ec91050_2532_1_381.{ec_u_3, ec_u_4} ι M h a (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ι (ec91050_2532_1_494.{ec_u_3, ec_u_4} ι M h a b) (ec91050_2532_1_466.{ec_u_3, ec_u_4} ι M h a b)) (ec91050_2532_1_441.{ec_u_3, ec_u_4} ι M h a)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_506.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_488.{ec_u_3, ec_u_4} ι M h a b fun (a_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ ec91050_2532_1_491.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_509.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_498.{ec_u_3, ec_u_4} ι M h a b (ec91050_2532_1_487.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_510.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (fun (a_1 : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (ec91050_2532_1_477.{ec_u_3, ec_u_4} ι M h a b) (ec91050_2532_1_485.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_511.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_465.{ec_u_3, ec_u_4} ι M h b (@Function.comp.{1, 1, ec_u_3 + 1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ι (ec91050_2532_1_494.{ec_u_3, ec_u_4} ι M h a b) (ec91050_2532_1_467.{ec_u_3, ec_u_4} ι M h a b)) (ec91050_2532_1_479.{ec_u_3, ec_u_4} ι M h b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_514.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_498.{ec_u_3, ec_u_4} ι M h a b (ec91050_2532_1_496.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_515.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (ec91050_2532_1_510.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_516.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.enumerate.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (ec91050_2532_1_510.{ec_u_3, ec_u_4} ι M h a b)

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_520.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ OAI.NumberTheory.Transcendence.Effective.semi (@Exists.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) fun (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ And (∀ (i : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))), @Eq.{ec_u_3 + 1} ι (ec91050_2532_1_494.{ec_u_3, ec_u_4} ι M h a b (x i)) (ec91050_2532_1_494.{ec_u_3, ec_u_4} ι M h a b i)) (∀ (i : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))), @Eq.{ec_u_4 + 1} M (ec91050_2532_1_502.{ec_u_3, ec_u_4} ι M h a b (ec91050_2532_1_481.{ec_u_3, ec_u_4} ι M h a b x (ec91050_2532_1_487.{ec_u_3, ec_u_4} ι M h a b)) i) (ec91050_2532_1_502.{ec_u_3, ec_u_4} ι M h a b (ec91050_2532_1_481.{ec_u_3, ec_u_4} ι M h a b x (ec91050_2532_1_496.{ec_u_3, ec_u_4} ι M h a b)) i)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_521.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) (ec91050_2532_1_510.{ec_u_3, ec_u_4} ι M h a b) fun (x : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) ↦ OAI.NumberTheory.Transcendence.Effective.semi (And (∀ (i : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))), @Eq.{ec_u_3 + 1} ι (ec91050_2532_1_494.{ec_u_3, ec_u_4} ι M h a b (x i)) (ec91050_2532_1_494.{ec_u_3, ec_u_4} ι M h a b i)) (∀ (i : Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))), @Eq.{ec_u_4 + 1} M (ec91050_2532_1_502.{ec_u_3, ec_u_4} ι M h a b (ec91050_2532_1_481.{ec_u_3, ec_u_4} ι M h a b x (ec91050_2532_1_487.{ec_u_3, ec_u_4} ι M h a b)) i) (ec91050_2532_1_502.{ec_u_3, ec_u_4} ι M h a b (ec91050_2532_1_481.{ec_u_3, ec_u_4} ι M h a b x (ec91050_2532_1_496.{ec_u_3, ec_u_4} ι M h a b)) i)))

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_522.{ec_u_4} :
    (M : Type ec_u_4) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_4) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_4 + 1} M) ↦ ec91050_2532_1_432.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_525.{ec_u_3} :
    (ι : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → ι → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) ↦ ec91050_2532_1_429.{ec_u_3} ι h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_526.{ec_u_4} :
    (M : Type ec_u_4) → AddCommMonoid.{ec_u_4} M → Zero.{ec_u_4} M :=
  fun (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) ↦ ec91050_2532_1_431.{ec_u_4} M h

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_530.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_478.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_531.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) b) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) b)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_444.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_532.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_440.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_533.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) M (ec91050_2532_1_301.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_441.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_534.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) M (ec91050_2532_1_431.{ec_u_4} M h) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_479.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_535.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_471.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_536.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → Prod.{ec_u_3, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a) → ι) (@Finsupp.{0, ec_u_4} (Fin (@Sigma.fst.{0, max ec_u_3 ec_u_4} Nat (fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_147.{ec_u_4} M h))) a)) M (ec91050_2532_1_147.{ec_u_4} M h)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_439.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_537.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_454.{ec_u_3, ec_u_4} ι M h b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_539.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_442.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_540.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_445.{ec_u_3, ec_u_4} ι M h a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_541.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_492.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_542.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_499.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_543.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_487.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_544.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_521.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_546.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_506.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_547.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_509.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_548.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_460.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_549.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_515.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_550.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_520.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_552.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_477.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_553.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_488.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_554.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_491.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_558.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_503.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_559.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_511.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_560.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_490.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_561 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_448 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_562.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_481.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_567.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (ec91050_2532_1_431.{ec_u_4} M h) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → M :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_502.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_569.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_514.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_570.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) ↦ ec91050_2532_1_457.{ec_u_3, ec_u_4} ι M h h_1 a

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_571.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{0, ec_u_4} (Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b))) M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_496.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_572.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_467.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_573.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b) → ι) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} ι) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_480.{ec_u_3, ec_u_4} ι M h h_1 b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_575.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → @Finsupp.{ec_u_3, ec_u_4} ι M (@AddZero.toZero.{ec_u_4} M (@AddZeroClass.toAddZero.{ec_u_4} M (@AddMonoid.toAddZeroClass.{ec_u_4} M (@AddCommMonoid.toAddMonoid.{ec_u_4} M h)))) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_505.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_576.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (@Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_516.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_577.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_489.{ec_u_3, ec_u_4} ι M h a b

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_579 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec91050_2532_1_451 token token_1 token_2 token_3 token_4

omit [AddCommMonoid M] in
@[reducible] noncomputable def ec91050_2532_1_580.{ec_u_3, ec_u_4} :
    (ι : Type ec_u_3) → (M : Type ec_u_4) → (h : AddCommMonoid.{ec_u_4} M) → (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) → (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) → Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a) → Sum.{0, 0} (Fin (ec91050_2532_1_309.{ec_u_3, ec_u_4} ι M h a)) (Fin (ec91050_2532_1_438.{ec_u_3, ec_u_4} ι M h b)) :=
  fun (ι : Type ec_u_3) (M : Type ec_u_4) (h : AddCommMonoid.{ec_u_4} M) (a : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_240.{ec_u_4} M h))) (b : @Sigma.{0, max ec_u_4 ec_u_3} Nat fun (n : Nat) ↦ Prod.{ec_u_3, ec_u_4} (Fin n → ι) (@Finsupp.{0, ec_u_4} (Fin n) M (ec91050_2532_1_368.{ec_u_4} M h))) ↦ ec91050_2532_1_466.{ec_u_3, ec_u_4} ι M h a b

universe u_5

universe u_6

end OAI.NumberTheory.Transcendence.Effective
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Algorithm_Violation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transfer of a violation

Identify the internal predicate `Bad` with a violation of the inequality.
The interpretation works uniformly for quoted standard codes.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

open ManySortedModel

variable (M : ManySortedModel World)

set_option synthInstance.maxSize 12288

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Uniform event for badness at quoted parameters. -/
def violations : Event Violations := by
  exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp OAI.NumberTheory.EffectiveVojta.Algorithm.World (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel OAI.NumberTheory.EffectiveVojta.Algorithm.World) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic OAI.NumberTheory.EffectiveVojta.Algorithm.World M] (z : Int), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty OAI.NumberTheory.EffectiveVojta.Algorithm.World M ec71327_2765_1_38) (ec71327_2765_1_47 M z) (@Int.cast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@AddGroupWithOne.toIntCast (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@Ring.toAddGroupWithOne (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@CommRing.toRing (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Z OAI.NumberTheory.EffectiveVojta.Algorithm.World M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ OAI.NumberTheory.EffectiveVojta.Algorithm.World M inst)))) z)) OAI.NumberTheory.EffectiveVojta.Algorithm.Violations (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote_int OAI.NumberTheory.EffectiveVojta.Algorithm.World) ec71327_2765_1_465)

end OAI.NumberTheory.EffectiveVojta.Algorithm
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_ModSh_TensorOperations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.secEquiv_extend _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_scalar _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.one_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.regAt_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_univ _root_.OAI.NumberTheory.Transcendence.LineBundle.regOn_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principal_mul _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.sheets_regOn _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_one _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regAt _root_.OAI.NumberTheory.Transcendence.LineBundle.toMod_regOn _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.GermData.regAt_modSh _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.codRestrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_twist _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.restrict_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.hom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.onSet_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.HomRegOn.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.schemeId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topComp_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.topId_stalk_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.twist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.MapRegOn.appLE_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.bot_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.comap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.core_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.iSup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inclusion_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.inf_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.ker_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.le_core_iff _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.liftQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_comp_mkQ _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mapQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.map_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.mkQ_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.range_subtype _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.span_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.subtype_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.sup_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.top_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.homOfLine_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.lineHomEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.ModSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulEquiv_apply _root_.OAI.NumberTheory.Transcendence.ModSh.smulMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.appLE_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.app_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLine_stalk_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topComp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_lineMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.topId_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_apply _root_.OAI.NumberTheory.Transcendence.RingSh.secEquivOnSet_symm_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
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

variable (M N P)

variable {M N P}

variable {ι : Type*}

variable [Finite ι]

section

variable {M : ι → ModSh R}

def Multi.toSecMulti (f : Multi M N) : SecMulti M N :=
  ⟨f.sec, fun _ _ => rfl⟩

lemma exists_sec_pi {p : X.pt} (x : ∀ j, M j p) :
    ∃ (U : X.Obj) (i : X.ptOver U p) (s : ∀ j, (M j).Sec U), (fun j => s j p i) = x := by
  obtain ⟨U, i, s, rfl⟩ := (pi M).sheets.exists_sec x
  exact ⟨U, i, piSec M U s, rfl⟩

omit [Finite ι] in
lemma eval_update [DecidableEq ι] {U : X.Obj} (p : X.pt) (i : X.ptOver U p)
    (s : ∀ j, (M j).Sec U) (j : ι) (t : (M j).Sec U) :
    Function.update (fun k => s k p i) j (t p i) =
      (fun k => Function.update s j t k p i) :=
  (funext (Function.apply_update (fun j (s : (M j).Sec U) => s p i) s j t)).symm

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

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_RingSh_Restriction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp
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

def overRestrict (U : Opens X) :
    (e.modFunctor ⋙ SheafOfModules.overFunctor R' U) ⋙
      (Opens.sheafOfModulesEquivOver.{w} (X := TopCat.of X) U R').functor ≅
    onSetFunctor R U ⋙ (e.restrict U).modFunctor :=
  NatIso.ofComponents (fun M =>
    isoMk (fun V => {
      toEquiv := M.sheets.secInclude U V
      map_add' _ _ := rfl })
      (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl)) (fun _ => rfl)

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_LineBundle_InvertibleSheaves
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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

lemma isomorphic_iff {L M : X.Line} : L.Isomorphic M ↔ Nonempty (realize L ≅ realize M) := by
  rw [LineBundle.isomorphic_iff_equiv]
  constructor
  · rintro ⟨e⟩
    exact ⟨X.modFunctor.mapIso e.toIso⟩
  · rintro ⟨e⟩
    let i : L.toMod ≅ M.toMod := X.modEquivalence.fullyFaithfulFunctor.preimageIso e
    exact ⟨ModSh.Equiv.ofBijective i.hom ((ModSh.isIso_iff_bijective _).mp i.isIso_hom)⟩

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
-- module Solutions.OAIQ844VE.EffectiveVojta_Geometry_HeightCosts
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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

/-- A tuple generating `L` computes its price as projective height.
`g` is the cost of the evaluated tuple, scaled globally by `u`. -/
lemma AdelicPrice.generated
    {ι : Type*} (s : ι → X.Raw) (reg : ∀ i, L.Reg (s i))
    (gen : ∀ p, ∃ i, IsUnit (s i p))
    (u : M.ty F) (hu : u ≠ 0)
    (g : M.Cost F) (hg : ∀ v, IsGreatest {r | ∃ i, x.eval (s i) ≠ 0 ∧
      M.logAbs (u * x.eval (s i)) v = r} (g v)) :
    AdelicPrice x L (M.mean g) := by
  refine ⟨g - M.logAbs u, ?_, ?_⟩
  · rw [M.mean_sub, M.mean_logAbs, sub_zero]
  · intro v z hz t ht
    rw [Cost.sub_apply, map_sub]
    apply le_antisymm
    · -- No section contributes more than the frame.
      obtain ⟨i, hi, he⟩ := (hg v).1
      rw [← he, M.logAbs_mul hu hi, Cost.add_apply, map_add, add_sub_cancel_left]
      exact trim_eval_le_frame hz (reg i _) hi ht
    · -- Some section contributes exactly the frame.
      obtain ⟨i, hi⟩ := gen z.support
      obtain ⟨h, he⟩ := trim_eval_eq_frame hz (reg i _) hi ht
      rw [le_sub_iff_add_le', ← he, ← map_add]
      apply v.trim_mono
      exact (hg v).2 ⟨i, h, by rw [M.logAbs_mul hu h, Cost.add_apply]⟩

open Vojta Vojta.Comparison

end OAI.NumberTheory.EffectiveVojta.Geometry
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Comparison_VolumeCriterion
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Volume characterization of Big -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter

namespace OAI.NumberTheory.Vojta.Geometry

open Bridge

variable {k : Type} [Field k] {X : Scheme.{0}}

abbrev globalModule (π : X ⟶ Sp k) (L : X.Line) : Module k Γ(sheaf L, ⊤) :=
  Module.compHom _ (π.appTop.hom.comp Sp.global.toRingHom)

def h0 (π : X ⟶ Sp k) (L : X.Line) : ℕ :=
  letI := globalModule π L
  Module.finrank k Γ(sheaf L, ⊤)

structure VolumeFacts (π : X ⟶ Sp k) (L : X.Line) : Prop where
  finite : letI := globalModule π L; Module.Finite k Γ(sheaf L, ⊤)
  eff : Eff L ↔ 0 < h0 π L
  growth : ∃ d : ℕ, ↑d = topologicalKrullDim X ∧
    (Big L ↔ ∃ C : ℕ, ∃ᶠ n in atTop, n ^ d ≤ C * h0 π (L^n)) ∧
    (Big L → ∃ C : ℕ, ∀ᶠ n in atTop, n ^ d ≤ C * h0 π (L^n))

def VolumeSpec : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    [IsIntegral X] (π : X ⟶ Sp k) [IsProper π] (L : X.Line),
    VolumeFacts π L

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Comparison_VolumeGrowth
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bridge on bigness: proof -/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
variable (π : X ⟶ Sp k) (L : X.Line)

open Bridge

lemma eqv :
    letI := globalModule π L; letI := π.spFn.toAlgebra
    Nonempty (Γ(sheaf L, ⊤) ≃ₗ[k] Volume.sections π L) := by
  let := globalModule π L
  let := π.spFn.toAlgebra
  let f := Line.sections L
  let g : Γ(sheaf L, ⊤) →ₗ[k] Volume.sections π L :=
    { toFun := fun s => ⟨_, (f s).val, (f s).property, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun a s => Subtype.ext (by
        change X.germOs ⊤ (genericPoint X) trivial (π.appTop (Sp.global a)) *
          (f s).val (genericPoint X) = π.spCoord a (genericPoint X) * (f s).val (genericPoint X)
        erw [Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ,
          Scheme.Hom.mapOs_germOs]; rfl) }
  refine ⟨LinearEquiv.ofBijective g ⟨fun {s t} eq =>
    f.injective (Subtype.ext ((f s).property.eq_of_atGen_eq (f t).property
      (congrArg Subtype.val eq))), ?_⟩⟩
  rintro ⟨_, u, hu, rfl⟩
  obtain ⟨s, e⟩ := f.surjective ⟨u, hu⟩
  exact ⟨s, Subtype.ext (congrArg (fun x => X.atGen x.val) e)⟩

lemma compare : h0 π L = Volume.h0 π L :=
  letI := globalModule π L
  letI := π.spFn.toAlgebra
  (eqv π L).some.finrank_eq

theorem volumeSpec : VolumeSpec := by
  intro k _ _ X _ π _ L
  constructor
  · let := globalModule π L
    let := π.spFn.toAlgebra
    have := Volume.finite_sections π L
    exact Module.Finite.equiv (eqv π L).some.symm
  · rw [compare, Volume.eff_iff π L]
  · refine ⟨_, Volume.coe_dim π, ?_, ?_⟩
    · simp only [compare]
      exact Volume.big_iff_volume π L
    · simp only [compare]
      exact Volume.volume_of_big π L

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Logarithmic_BundleProperties
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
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

lemma post_bijective {P' : X.Modules} (i : P ≅ P') (j : N ≅ N') (a : Alt A P n)
    (ha : Function.Bijective (a.post (N := N))) :
    Function.Bijective ((a.post i.hom).post (N := N')) := by
  rw [← Function.Bijective.of_comp_iff _ (i.homCongr j).bijective]
  convert (congrPost j).bijective.comp ha using 1
  all_goals try with_reducible_and_instances rfl
  funext h
  change (a.post i.hom).post ((i.homCongr j) h) = (a.post h).post j.hom
  rw [post_comp, post_comp, i.homCongr_apply, i.hom_inv_id_assoc]

lemma exterior {P' : X.Modules} (i : P ≅ P') (a : Alt A P n)
    (ha : ∀ M, Function.Bijective (a.post (N := X.modFunctor.obj M))) :
    IsExterior A P' n := by
  let b := a.post i.hom
  refine ⟨b, fun N v => ?_⟩
  have hh : Function.Bijective (b.post (N := N)) :=
    post_bijective i (X.modEquivalence.counitIso.app N) a (ha _)
  obtain ⟨h, rfl⟩ := hh.surjective v
  exact ⟨h, fun _ _ => rfl, fun _ hh' => hh.injective (Alt.ext (funext fun U =>
    AlternatingMap.ext (hh' U)))⟩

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

lemma exterior {P : X.Modules} (i : F (M.exterior n) ≅ P) : IsExterior (F M) P n := by
  let a := ofSecAlt (M.wedgeSh n).toSecAlt
  refine Alt.exterior i a fun N => ?_
  have hf : Function.Bijective (X.modFunctor.map (X := M.exterior n) (Y := N)) :=
    ⟨X.modFunctor.map_injective, X.modFunctor.map_surjective⟩
  rw [← Function.Bijective.of_comp_iff _ hf]
  exact ((M.exteriorUniversal N n).trans altEquiv).bijective

lemma sections {U : X.Opens} {s : M.Raw} (hs : M.sheets.RegOn (U : Set X) s) :
    ∃ t : Γ(F M, U), ∀ x (hx : x ∈ U),
      X.modStalk M x ((F M).presheaf.germ U x hx t) = s x :=
  ⟨M.sheets.mkSec _ (Sheets.regOn_iff_good.mp hs), fun x hx => X.modStalk_germ M U x hx _⟩

open Topology Filter

lemma locFree (h : M.VBOfRank n) : LocFree (F M) n := by
  intro x
  obtain ⟨s, hs, e⟩ := ModSh.freeAt_iff_basis.mp (h x)
  have he : ∀ᶠ y : X in 𝓝 x, (∀ i, M.RegAt y (s i)) ∧
      ∃ b : Module.Basis (Fin n) (X.Os y) (M y), ∀ i, b i = s i y :=
    Eventually.and (eventually_all.mpr fun i => Sheets.RegAt.eventually (hs i)) e
  obtain ⟨U, hU, hO, hx⟩ := mem_nhds_iff.mp he
  choose t ht using fun i => sections (M := M) (U := ⟨U, hO⟩) (s := s i)
    (fun _ hy => (hU hy).1 i)
  refine ⟨⟨U, hO⟩, hx, t, fun y hy => ?_⟩
  obtain ⟨b, hb⟩ := (hU hy).2
  refine ⟨b.map (X.modStalk M y).symm, fun i => ?_⟩
  rw [Module.Basis.map_apply, hb, ← ht i y hy]
  exact (X.modStalk M y).symm_apply_apply _

lemma divisor {D : Set X} (hc : (boundaryIdeal D).IsCartier) :
    IsDivisorLine (boundaryIdeal D) (sheaf (boundaryLine D)) := by
  obtain ⟨t, ht⟩ := sections (M := (boundaryLine D).toMod) (U := ⊤) (s := boundarySection D)
    (fun x _ => (cuts_boundary hc).reg x)
  refine ⟨t, fun x => ⟨X.modStalk _ x, ?_⟩⟩
  have e : (X.modStalk (boundaryLine D).toMod x
      ((sheaf (boundaryLine D)).presheaf.germ ⊤ x trivial t) : X.Os x) =
      boundarySection D x := ht x _
  rw [e]
  exact ⟨(cuts_boundary hc).stalk x, (cuts_boundary hc).regular hc x⟩

open Scheme.IdealSheafData

lemma facts {k : Type} [Field k] [CharZero k] [IsIntegral X] [CompactSpace X]
    (π : X ⟶ Sp k) [IsProper π] : Facts π where
  snc D := by
    constructor
    · intro h
      have := h.smooth
      exact ⟨h.smooth, snc_iff_parameterSNC.mp h⟩
    · rintro ⟨_, h⟩
      exact snc_iff_parameterSNC.mpr h
  nc _ := nc_iff_parameterNC
  sncIdeal _ := parameterSNC_iff π
  ncIdeal _ := parameterNC_iff π
  coordinates _ := ⟨nc_iff_etaleLocallyCrossing, snc_iff_zariskiLocallyCrossing⟩
  geometric := by
    intro _ K _ _ _ X' p π' sq
    refine ⟨nc_iff_baseChange sq, fun I => ?_⟩
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have : Smooth π' := MorphismProperty.of_isPullback (P := @Smooth) sq ‹Smooth π›
    rw [parameterNC_iff π, parameterNC_iff π',
      show ((I.comap p).support : Set X') = p ⁻¹' I.support from
        Set.ext (fun _ => mem_support_comap ..), ← nc_iff_baseChange sq]
    refine and_congr_right fun h => ?_
    rw [h.boundaryIdeal_baseChange sq]
    refine ⟨fun e => congrArg (fun J : X.IdealSheafData => J.comap p) e,
      fun e => ext_stalk fun x => ?_⟩
    have : Surjective (Sp.map (algebraMap k K)) :=
      ⟨fun _ => ⟨Classical.ofNonempty, Subsingleton.elim _ _⟩⟩
    have : Surjective p := MorphismProperty.of_isPullback (P := @Surjective) sq.flip this
    have : Flat p := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
    obtain ⟨y, rfl⟩ := p.surjective x
    exact ideal_map_injective p y (by rw [← stalk_comap, ← stalk_comap, e])
  subset _ := SNC.nc
  empty := ⟨snc_empty _, ((LineBundle.Isomorphic.refl _).mul boundaryLine_empty).trans
    (by rw [mul_one])⟩
  divisor _ h := ⟨(coe_support_boundaryIdeal _).trans h.isClosed.closure_eq,
    reduced_boundaryIdeal _, divisor h.isCartier⟩
  canonical := by
    intro
    obtain ⟨n, e⟩ := constRdim π
    have h := cotangent.vb e
    let x : X := Classical.ofNonempty
    exact ⟨n, F (cotangent π), by rw [← π.rdim_eq_dim x, e],
      ⟨_, Scheme.relativeDx_universal (LogSch.unitsMap_strict π)⟩,
      locFree h, exterior (X.modFunctor.mapIso h.detEquiv.toIso)⟩

end BoundaryProperties

theorem logMeaning : LogMeaning := by
  intro _ _ _ _ _ π _
  have := QuasiCompact.compactSpace_of_compactSpace π
  exact BoundaryProperties.facts π

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Comparison_Variety
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints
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

open Geometry (logMeaning volumeSpec)
open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}}
variable {L L' : X.Line} {M N : X.Modules}

variable {k : Type} [Field k] {π : X ⟶ sp k}

/-! ### Positivity -/

/-! ### Uniqueness of the canonical bundle -/

variable [CharZero k] [IsIntegral X]

lemma normalCrossings_iff (π : X ⟶ sp k) [IsProper π] [Smooth π] (D : X.IdealSheafData) :
    HasNormalCrossings D ↔ Geometry.NC π D.support ∧ D = vanishing D.support :=
  (logMeaning π).ncIdeal D

lemma divisor (π : X ⟶ sp k) [IsProper π] [Smooth π]
    {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    IsReduced D.subscheme ∧ IsEffectiveCartier D ∧ D = vanishing (D.support : Set X) := by
  obtain ⟨h', e⟩ := (normalCrossings_iff π D).mp h
  refine ⟨?_, (effectiveCartier_iff D).mpr ?_, e⟩
  · rw [e]
    exact ((logMeaning π).divisor _ h').2.1
  · rw [e]
    have := QuasiCompact.compactSpace_of_compactSpace π
    exact h'.isCartier

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Geometry_JacobianInequality
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_add _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_neg _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_smul _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_sub _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.pull_zero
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
lemma big_height [M.Saturated] [IsIntegral X]
    (π : X ⟶ Sp k) [IsProper π]
    {x : X.pt (M.ty F)} (hx : x.support = genericPoint X)
    {A : X.Line} (hA : Big A) {q} (hq : AdelicPrice x A q)
    (a : X.Fn) :
    ∃ n b : ℕ, 0 < n ∧ M.height (x.evalFn hx a) ≤ n * q + b := by
  obtain ⟨n, hn, s, t, hs, ht, hs', ht'⟩ := big_eval_ratio π hx hA a
  obtain ⟨g, rfl, hg⟩ := hq
  have localBound (v : M.Place F) :
      v.trim (((M.logAbs (x.evalFn hx a) ⊔ 0) + M.logAbs (x.eval s)) v) ≤ v.trim ((n • g) v) := by
    obtain ⟨z, hz⟩ := exists_center π x v
    obtain ⟨u, hu⟩ := A.exists_frame' z.support
    have hu' : (A ^ n).RegAt z.support ((u ^ n).val) := by
      rw [Units.val_pow_eq_pow_val]
      exact hu.pow n
    have h : v.trim ((n • g) v) = v.trim (M.logAbs (x.eval ((u ^ n).val)) v) := by
      rw [Units.val_pow_eq_pow_val, map_pow, M.logAbs_apply, map_pow, M.log_pow,
        ← M.logAbs_apply, Cost.nsmul_apply, ← nsmul_eq_mul, ← nsmul_eq_mul,
        map_nsmul, map_nsmul, hg v z hz u hu]
    rw [h, Cost.add_apply, Cost.sup_apply, Cost.zero_apply]
    rcases le_or_gt (M.logAbs (x.evalFn hx a) v) 0 with hle | hpos
    · rw [sup_eq_right.mpr hle, zero_add]
      exact trim_eval_le_frame hz (hs _) hs' hu'
    · have ha : x.evalFn hx a ≠ 0 := by
        intro ha
        rw [ha, M.logAbs_zero, Cost.zero_apply] at hpos
        exact lt_irrefl _ hpos
      rw [sup_eq_left.mpr hpos.le, ← Cost.add_apply, ← M.logAbs_mul ha hs', ← ht']
      exact trim_eval_le_frame hz (ht _) (by rw [ht']; exact mul_ne_zero ha hs') hu'
  obtain ⟨b, hb⟩ := M.mean_trim_le localBound
  rw [M.mean_add, M.mean_logAbs, add_zero, ← M.height_eq_mean, M.mean_nsmul] at hb
  exact ⟨n, b, hn, hb⟩

/- H = ε q + r must be unlimited. If r is unlimited, even the comparison
with height at 0 suffices. In positive dimension, use a transcendental value
and Northcott. -/
lemma scale [M.Saturated]
    (northcott : Northcott M F) (hdeg : ∃ n : ℕ, M.degree F ≤ n)
    [IsIntegral X] (π : X ⟶ Sp k) [IsProper π]
    {x : X.pt (M.ty F)} (hx : x.support = genericPoint X)
    {A : X.Line} (hA : Big A) {q} (hq : AdelicPrice x A q)
    {ε : ℚ} (he : 0 < ε) {r : M.R}
    (hr : Unlimited r ∨ (0 < topologicalKrullDim X ∧ ∃ n : ℕ, -(n : M.R) ≤ r)) :
    Unlimited (ε * q + r) ∧ ∀ a, Modest (ε * q + r) (M.height (x.evalFn hx a)) := by
  have he' : (0 : M.R) < ε := by exact_mod_cast he
  have hb := big_height π hx hA hq
  have hr' : ∃ n : ℕ, -(n : M.R) ≤ r :=
    hr.elim (fun h => ⟨0, by simpa using h.pos.le⟩) And.right
  obtain ⟨t, ht⟩ := hr'
  -- An upper bound on H controls all heights.
  have bound {T B : M.R} (hT : 1 ≤ T) (hm : Modest T B) (h : ε * q + r ≤ B) (a) :
      Modest T (M.height (x.evalFn hx a)) := by
    obtain ⟨n, b, -, hineq⟩ := hb a
    have hq' : q ≤ (ε : M.R)⁻¹ * (B + t) :=
      (le_inv_mul_iff₀ he').mpr (by linarith only [h, ht])
    apply Modest.of_le _ (M.height_nonneg _) (hineq.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hq' (by positivity)) _))
    rw [← Rat.cast_inv]
    exact ((Limited.natCast n).mul_modest ((Limited.ratCast _).mul_modest
      (hm.add ((Limited.natCast t).modest_of_one_le hT)))).add
      ((Limited.natCast b).modest_of_one_le hT)
  have hH : Unlimited (ε * q + r) := by
    intro m
    by_contra! h
    rcases hr with hr | ⟨hdim, -⟩
    · obtain ⟨n, b, hn, hineq⟩ := hb 0
      have hone : (1 : M.R) ≤ n := by exact_mod_cast hn
      apply not_lt_of_ge _ (hr.gt (((Limited.natCast n).mul (Limited.natCast m)).add
        ((Limited.ratCast ε).mul (Limited.natCast b))))
      linarith only [mul_le_mul_of_nonneg_left h (zero_le_one.trans hone),
        mul_nonneg he'.le ((M.height_nonneg _).trans hineq),
        le_mul_of_one_le_left hr.nonneg hone]
    · obtain ⟨a, ha⟩ := exists_transcendental_value π hdim hx
      apply ha
      apply northcott hdeg
      exact modest_one_iff.mp (bound le_rfl (Limited.natCast m).modest_one h a)
  exact ⟨hH, bound hH.one_lt.le (Modest.self hH.nonneg) le_rfl⟩

section Atlas
variable [IsIntegral Y]
  {L : Y.Line} {f : Y ⟶ X} {D : Set X} {c : M.Cost F} {y : Y.pt (M.ty F)}

variable [CharZero Y.Fn]

lemma local_gain
    (πY : Y ⟶ Sp k) [IsProper πY]
    (hy : y.support = genericPoint Y) (hc : ContactCost (f.pt y) D c)
    {K : X.Line} {g : M.Cost F} (hg : FrameCost (f.pt y) K g)
    (T : Atlas L (f ⁻¹' D))
    {s : Y.Raw} (hs : (L / f.lineMap K).Reg s) (hs' : y.eval s ≠ 0)
    (v : M.Place F) :
    v.trim ((g - c + M.logAbs (y.eval s) - M.logAbs (y.eval T.refFrame)) v) ≤
    v.trim (gain (y.evalFn hy ∘ jac T) (fun a => y.evalFn hy ∘ T.f a) v) := by
  obtain ⟨z, hz⟩ := exists_center πY y v
  obtain ⟨a, ha, ha'⟩ := T.cover z.support
  obtain ⟨u, hu⟩ := K.exists_frame' (f.pt z).support
  have he := hg v (f.pt z) (by rw [← Scheme.pt.pt_map, hz]) u hu
  have hpen := trim_penalty hy hc hz ha'
  have hreg : L.RegAt z.support (s * f.rawMap u) := by
    simpa only [div_mul_cancel] using (hs _).mul (hu.pull f z.support)
  have hframe := trim_eval_le_frame hz hreg
    (by rw [map_mul, ← y.eval_pt]; exact mul_ne_zero hs' (eval_unit_ne_zero _ _)) ha
  have hjac : y.evalFn hy (jac T a) ≠ 0 := (map_ne_zero _).mpr (T.det_ne_zero a)
  rw [map_mul, ← y.eval_pt, eval_frame T hy, M.logAbs_mul hs' (eval_unit_ne_zero _ _),
    M.logAbs_mul (eval_unit_ne_zero _ _) hjac, Cost.add_apply, Cost.add_apply,
    map_add, map_add, ← he] at hframe
  refine le_trans ?_ (v.trim_mono (le_gain _ _ _ a))
  rw [Function.comp_apply, Cost.sub_apply, Cost.add_apply, Cost.sub_apply,
    map_sub, map_sub, map_add, map_sub]
  linarith only [hframe, hpen]

lemma atlas_bound
    [Algebra.EssFiniteType ℚ Y.Fn] [M.Saturated]
    (hjac : NumberFieldJacobianBound M F) (hdeg : ∃ n : ℕ, M.degree F ≤ n)
    (πY : Y ⟶ Sp k) [IsProper πY]
    (hy : y.support = genericPoint Y) (hc : ContactCost (f.pt y) D c)
    {K : X.Line} {p} (hp : AdelicPrice (f.pt y) K p)
    (T : Atlas L (f ⁻¹' D))
    {s : Y.Raw} (hs : (L / f.lineMap K).Reg s) (hs' : y.eval s ≠ 0)
    {H} (hH : Unlimited H) (hm : ∀ a, Modest H (M.height (y.evalFn hy a))) :
    p ≤ M.mean c + M.disc F + H := by
  obtain ⟨g, rfl, hg⟩ := hp
  obtain ⟨n, h⟩ := M.mean_trim_le (local_gain πY hy hc hg T hs hs')
  rw [M.mean_sub, M.mean_add, M.mean_sub, M.mean_logAbs, M.mean_logAbs,
    add_zero, sub_zero] at h
  have h' := hjac hdeg H hH _ hm T.b T.f T.nonzero (jac T) (fun _ => rfl) T.det_ne_zero
  have h'' := (h'.add ((Limited.natCast n).little hH).minor).le
  rw [sub_add_eq_add_sub, sub_le_iff_le_add'] at h''
  rw [add_assoc, ← sub_le_iff_le_add']
  exact h.trans h''

end Atlas

end OAI.NumberTheory.EffectiveVojta.Geometry
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HerbrandSearch_Computability
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv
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

noncomputable local instance instERepTest : ERep Test where
  task t := getE t.support ∧ₑ getE t.eval

/-! ## Computing ground terms -/

/-! ## Game and goals -/

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational chart polynomial with explicit thresholds

The bounds on the degrees and numbers of chart generators combine
with the explicit threshold on Witt length to produce a polynomial
admitting representatives on all charts.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial Filter Real

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_511 :
    Nat :=
  ec70422_1646_1_500 (nat_lit 1)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


