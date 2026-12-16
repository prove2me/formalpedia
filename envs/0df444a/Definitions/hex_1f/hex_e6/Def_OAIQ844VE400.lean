-- Prove2me | Definitions.hex_1f.hex_e6.Def_OAIQ844VE400
-- name    : OAIQ844VE400
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T22:18:47.029483+00:00
-- url     : https://prove2.me/theorems/1fe6599a-263c-5655-93bd-b5d014628fbd
-- title:
--   Definitions bundle OAIQ844VE400 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 300 declarations of OpenAI's Lean: 271 definitions and 29 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_239`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_240`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_241`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_242`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_243`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_244`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_245`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_246`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_247`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_252`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_257`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_258`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_259`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_262`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_263`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_264`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_265`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_266`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_267`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_270`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_273`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_278`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_279`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_280`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_281`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_282`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_283`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_284`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_286`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_3696_1_290`, `OAI.NumberTheory.EffectiveVojta.HeightReading.shadow`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5404`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5432`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5446`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5477`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5498`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5579`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5584`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5596`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5625` and 231 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_ContactReading_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ContactReading/Transfer.lean), [`EffectiveVojta_HeightReading_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HeightReading/Transfer.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`Transcendence_Eff_MvPolynomial`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/MvPolynomial.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE392` and `OAIQ844VE393` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE407`, `OAIQ844VE408` and `OAIQ844VE409`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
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
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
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
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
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
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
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
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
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
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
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
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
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
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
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
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_6c.hex_1e.Def_OAIQ844VE392
import Definitions.hex_67.hex_1c.Def_OAIQ844VE393

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_MvPolynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

section
open AddMonoidAlgebra


@[reducible] noncomputable def ec33358_12426_1_154.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @DFunLike.coe.{max (max (ec_u_3 + 1) (ec_u_2 + 1)) (ec_u_1 + 1), max (max (ec_u_3 + 1) (ec_u_2 + 1)) (ec_u_1 + 1), max (max (ec_u_3 + 1) (ec_u_2 + 1)) (ec_u_1 + 1)} (@RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (fun (x : @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) ↦ @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_142.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_136.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)

@[reducible] noncomputable def ec33358_12426_1_159.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_62.{ec_u_3} N h

@[reducible] noncomputable def ec33358_12426_1_160.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_12426_1_63.{ec_u_1} R h

@[reducible] noncomputable def ec33358_12426_1_161.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → M → N → Prod.{ec_u_2, ec_u_3} M N :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) ↦ ec33358_12426_1_59.{ec_u_2, ec_u_3} M N

@[reducible] noncomputable def ec33358_12426_1_162.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → (N → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_61.{ec_u_3} N h

@[reducible] noncomputable def ec33358_12426_1_163.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → (M → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) ↦ ec33358_12426_1_56.{ec_u_2} M h

@[reducible] noncomputable def ec33358_12426_1_164.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) ↦ ec33358_12426_1_60.{ec_u_2} M h

@[reducible] noncomputable def ec33358_12426_1_165.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (mn : Prod.{ec_u_2, ec_u_3} M N) ↦ ec33358_12426_1_66.{ec_u_2, ec_u_3} M N mn

@[reducible] noncomputable def ec33358_12426_1_166.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_3} M N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ ec33358_12426_1_71.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_167.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_87.{ec_u_2, ec_u_3} M N h h_1

@[reducible] noncomputable def ec33358_12426_1_168.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_3} N → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1

@[reducible] noncomputable def ec33358_12426_1_169.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (mn : Prod.{ec_u_2, ec_u_3} M N) ↦ ec33358_12426_1_167.{ec_u_2, ec_u_3} M N h h_1 mn

@[reducible] noncomputable def ec33358_12426_1_171.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_3} M N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (mn : Prod.{ec_u_2, ec_u_3} M N) ↦ ec33358_12426_1_166.{ec_u_1, ec_u_2, ec_u_3} R M N h mn

@[reducible] noncomputable def ec33358_12426_1_172.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_173.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Mul.{max ec_u_2 ec_u_1 ec_u_3} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_174.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_148.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_175.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Mul.{max (max ec_u_2 ec_u_3) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_176.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_179.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (mn : Prod.{ec_u_2, ec_u_3} M N) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_2 + 1) (ec_u_3 + 1)} (Prod.{ec_u_2, ec_u_3} M N) (ec33358_12426_1_67.{ec_u_2, ec_u_3} M N h h_1) mn

@[reducible] noncomputable def ec33358_12426_1_180.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → (N → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_162.{ec_u_3} N h

@[reducible] noncomputable def ec33358_12426_1_181.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) ↦ ec33358_12426_1_164.{ec_u_2} M h

@[reducible] noncomputable def ec33358_12426_1_182.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_159.{ec_u_3} N h

@[reducible] noncomputable def ec33358_12426_1_183.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → (M → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) ↦ ec33358_12426_1_163.{ec_u_2} M h

@[reducible] noncomputable def ec33358_12426_1_184 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_12426_1_185.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → M → N → Prod.{ec_u_2, ec_u_3} M N :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) ↦ ec33358_12426_1_161.{ec_u_2, ec_u_3} M N

@[reducible] noncomputable def ec33358_12426_1_186 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_12426_1_184 token)

@[reducible] noncomputable def ec33358_12426_1_187.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (mn : Prod.{ec_u_2, ec_u_3} M N) ↦ ec33358_12426_1_165.{ec_u_2, ec_u_3} M N mn

@[reducible] noncomputable def ec33358_12426_1_188.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_12426_1_160.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_12426_1_189.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_3} N → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_168.{ec_u_1, ec_u_3} R N h h_1

@[reducible] noncomputable def ec33358_12426_1_190.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_3} M N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ ec33358_12426_1_166.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_191.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_167.{ec_u_2, ec_u_3} M N h h_1

@[reducible] noncomputable def ec33358_12426_1_192.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (mn : Prod.{ec_u_2, ec_u_3} M N) ↦ ec33358_12426_1_179.{ec_u_2, ec_u_3} M N h h_1 mn

@[reducible] noncomputable def ec33358_12426_1_194.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (mn : Prod.{ec_u_2, ec_u_3} M N) ↦ ec33358_12426_1_169.{ec_u_2, ec_u_3} M N h h_1 mn

@[reducible] noncomputable def ec33358_12426_1_195.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_176.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_196.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_172.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_197.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Mul.{max (max ec_u_2 ec_u_3) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_175.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_198.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Mul.{max ec_u_2 ec_u_1 ec_u_3} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_173.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_199.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_174.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_204 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_12426_1_186 token token_1

@[reducible] noncomputable def ec33358_12426_1_205.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → (N → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_180.{ec_u_3} N h

@[reducible] noncomputable def ec33358_12426_1_206.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) ↦ ec33358_12426_1_181.{ec_u_2} M h

@[reducible] noncomputable def ec33358_12426_1_207.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_182.{ec_u_3} N h

@[reducible] noncomputable def ec33358_12426_1_208.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → M → N → Prod.{ec_u_2, ec_u_3} M N :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) ↦ ec33358_12426_1_185.{ec_u_2, ec_u_3} M N

@[reducible] noncomputable def ec33358_12426_1_209 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_12426_1_204 token token_1)

@[reducible] noncomputable def ec33358_12426_1_210.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_12426_1_188.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_12426_1_212.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (mn : Prod.{ec_u_2, ec_u_3} M N) ↦ ec33358_12426_1_187.{ec_u_2, ec_u_3} M N mn

@[reducible] noncomputable def ec33358_12426_1_215.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_191.{ec_u_2, ec_u_3} M N h h_1

@[reducible] noncomputable def ec33358_12426_1_216.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_3} M N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ ec33358_12426_1_190.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_217.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_3} N → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_189.{ec_u_1, ec_u_3} R N h h_1

@[reducible] noncomputable def ec33358_12426_1_218.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (mn : Prod.{ec_u_2, ec_u_3} M N) ↦ ec33358_12426_1_194.{ec_u_2, ec_u_3} M N h h_1 mn

@[reducible] noncomputable def ec33358_12426_1_219.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (mn : Prod.{ec_u_2, ec_u_3} M N) ↦ ec33358_12426_1_192.{ec_u_2, ec_u_3} M N h h_1 mn

@[reducible] noncomputable def ec33358_12426_1_221.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Mul.{max ec_u_2 ec_u_1 ec_u_3} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_198.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_222.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Mul.{max (max ec_u_2 ec_u_3) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_197.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_223.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_195.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_224.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_196.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_225.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_199.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_230.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_207.{ec_u_3} N h

@[reducible] noncomputable def ec33358_12426_1_231 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_12426_1_204 token token_1

@[reducible] noncomputable def ec33358_12426_1_232 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_12426_1_209 token token_1

@[reducible] noncomputable def ec33358_12426_1_233.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → M → N → Prod.{ec_u_2, ec_u_3} M N :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (m : M) ↦ ec33358_12426_1_208.{ec_u_2, ec_u_3} M N m

@[reducible] noncomputable def ec33358_12426_1_234.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (m : M) ↦ ec33358_12426_1_206.{ec_u_2} M h m

@[reducible] noncomputable def ec33358_12426_1_235.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_12426_1_210.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_12426_1_236.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_215.{ec_u_2, ec_u_3} M N h h_1

@[reducible] noncomputable def ec33358_12426_1_237.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_3} M N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ ec33358_12426_1_216.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_238.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_3} N → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_217.{ec_u_1, ec_u_3} R N h h_1

@[reducible] noncomputable def ec33358_12426_1_240.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_225.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_241.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Mul.{max (max ec_u_2 ec_u_3) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_222.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_242.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_223.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_243.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Mul.{max ec_u_2 ec_u_1 ec_u_3} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_221.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_244.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_91.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m

@[reducible] noncomputable def ec33358_12426_1_245.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_224.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_249.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (m : M) ↦ ec33358_12426_1_234.{ec_u_2} M h m

@[reducible] noncomputable def ec33358_12426_1_250.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (n : N) ↦ ec33358_12426_1_230.{ec_u_3} N h n

@[reducible] noncomputable def ec33358_12426_1_251.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_12426_1_235.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_12426_1_252 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_12426_1_232 token token_1 token_2

@[reducible] noncomputable def ec33358_12426_1_253.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_3} N → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_238.{ec_u_1, ec_u_3} R N h h_1

@[reducible] noncomputable def ec33358_12426_1_254.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → N → R → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (n : N) ↦ ec33358_12426_1_65.{ec_u_1, ec_u_3} R N h n

@[reducible] noncomputable def ec33358_12426_1_255.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → M → N → Prod.{ec_u_2, ec_u_3} M N :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (m : M) (n : N) ↦ ec33358_12426_1_233.{ec_u_2, ec_u_3} M N m n

@[reducible] noncomputable def ec33358_12426_1_256.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_3} M N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ ec33358_12426_1_237.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_257 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_12426_1_252 token token_1 token_2)

@[reducible] noncomputable def ec33358_12426_1_258.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_236.{ec_u_2, ec_u_3} M N h h_1

@[reducible] noncomputable def ec33358_12426_1_259.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → R → N → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (r : R) (n : N) ↦ ec33358_12426_1_254.{ec_u_1, ec_u_3} R N h n r

@[reducible] noncomputable def ec33358_12426_1_261.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_242.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_262.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_245.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_263.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_240.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_264.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_244.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m

@[reducible] noncomputable def ec33358_12426_1_265.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Mul.{max ec_u_2 ec_u_1 ec_u_3} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_243.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_266.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Mul.{max (max ec_u_2 ec_u_3) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_241.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_270.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → R → M → N → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (r : R) (m : M) (n : N) ↦ ec33358_12426_1_88.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m (ec33358_12426_1_259.{ec_u_1, ec_u_3} R N h r n)

@[reducible] noncomputable def ec33358_12426_1_273.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_12426_1_251.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_12426_1_274 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_12426_1_252 token token_1 token_2

@[reducible] noncomputable def ec33358_12426_1_275.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (m : M) ↦ ec33358_12426_1_249.{ec_u_2} M h m

@[reducible] noncomputable def ec33358_12426_1_276.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (n : N) ↦ ec33358_12426_1_250.{ec_u_3} N h n

@[reducible] noncomputable def ec33358_12426_1_277.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_3} N → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_253.{ec_u_1, ec_u_3} R N h h_1

@[reducible] noncomputable def ec33358_12426_1_278.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_3} M N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ ec33358_12426_1_256.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_279 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_12426_1_257 token token_1 token_2 token_3

@[reducible] noncomputable def ec33358_12426_1_280.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_258.{ec_u_2, ec_u_3} M N h h_1

@[reducible] noncomputable def ec33358_12426_1_281.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → M → N → Prod.{ec_u_2, ec_u_3} M N :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (m : M) (n : N) ↦ ec33358_12426_1_255.{ec_u_2, ec_u_3} M N m n

@[reducible] noncomputable def ec33358_12426_1_282.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → R → N → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (r : R) (n : N) ↦ ec33358_12426_1_259.{ec_u_1, ec_u_3} R N h r n

@[reducible] noncomputable def ec33358_12426_1_287.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_261.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_288.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_263.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_289.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Mul.{max ec_u_2 ec_u_1 ec_u_3} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_265.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_290.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_262.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_291.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_264.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m

@[reducible] noncomputable def ec33358_12426_1_292.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Mul.{max (max ec_u_2 ec_u_3) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_266.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_297.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (n : N) ↦ ec33358_12426_1_276.{ec_u_3} N h n

@[reducible] noncomputable def ec33358_12426_1_298.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_12426_1_273.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_12426_1_299.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (m : M) ↦ ec33358_12426_1_275.{ec_u_2} M h m

@[reducible] noncomputable def ec33358_12426_1_301.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_3} N → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_277.{ec_u_1, ec_u_3} R N h h_1

@[reducible] noncomputable def ec33358_12426_1_303 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_12426_1_279 token token_1 token_2 token_3

@[reducible] noncomputable def ec33358_12426_1_304.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → M → N → Prod.{ec_u_2, ec_u_3} M N :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (m : M) (n : N) ↦ ec33358_12426_1_281.{ec_u_2, ec_u_3} M N m n

@[reducible] noncomputable def ec33358_12426_1_306.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → R → N → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (r : R) (n : N) ↦ ec33358_12426_1_282.{ec_u_1, ec_u_3} R N h r n

@[reducible] noncomputable def ec33358_12426_1_307.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Mul.{max ec_u_2 ec_u_1 ec_u_3} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_289.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_308.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_287.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_309.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Mul.{max (max ec_u_2 ec_u_3) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_292.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_310.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_290.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_311.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_291.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m

@[reducible] noncomputable def ec33358_12426_1_320.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_12426_1_57.{ec_u_1} R h

@[reducible] noncomputable def ec33358_12426_1_321.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_12426_1_63.{ec_u_1} R h

@[reducible] noncomputable def ec33358_12426_1_322.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_62.{ec_u_3} N h

@[reducible] noncomputable def ec33358_12426_1_323.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → (N → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_61.{ec_u_3} N h

@[reducible] noncomputable def ec33358_12426_1_325.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (m : M) ↦ ec33358_12426_1_60.{ec_u_2} M h m

@[reducible] noncomputable def ec33358_12426_1_327.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → M → N → Prod.{ec_u_2, ec_u_3} M N :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (m : M) ↦ ec33358_12426_1_59.{ec_u_2, ec_u_3} M N m

@[reducible] noncomputable def ec33358_12426_1_330.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ ec33358_12426_1_121.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_332.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ ec33358_12426_1_122.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_333.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_3} M N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ ec33358_12426_1_74.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_335.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → {β : @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → Type (max (max ec_u_3 ec_u_2) ec_u_1)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_3 ec_u_2) ec_u_1) + 1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → ((x : @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_3 ec_u_2) ec_u_1) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_3 ec_u_2) ec_u_1) + 1} ((x : @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → β x) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @ec33358_12426_1_76.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_336.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_3} N → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1

@[reducible] noncomputable def ec33358_12426_1_337.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_3 + 1) (ec_u_2 + 1)} (Prod.{ec_u_2, ec_u_3} M N) :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_67.{ec_u_2, ec_u_3} M N h h_1

@[reducible] noncomputable def ec33358_12426_1_339.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_129.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1

@[reducible] noncomputable def ec33358_12426_1_340.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_123.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1

@[reducible] noncomputable def ec33358_12426_1_341.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → @RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_136.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_342.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → NonAssocSemiring.{max (max ec_u_2 ec_u_3) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_99.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_343.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_91.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m

@[reducible] noncomputable def ec33358_12426_1_344.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_152.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_345.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_120.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_346.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_88.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m

@[reducible] noncomputable def ec33358_12426_1_347.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → FunLike.{max (max (ec_u_3 + 1) (ec_u_2 + 1)) (ec_u_1 + 1), max (max (ec_u_3 + 1) (ec_u_2 + 1)) (ec_u_1 + 1), max (max (ec_u_3 + 1) (ec_u_2 + 1)) (ec_u_1 + 1)} (@RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_142.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_349.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → FunLike.{max (max (ec_u_1 + 1) (ec_u_2 + 1)) (ec_u_3 + 1), (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_137.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_350.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → FunLike.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_143.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_351.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → NonAssocSemiring.{max ec_u_2 ec_u_1 ec_u_3} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_98.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_352.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_154.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_353.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_357.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) (m : M) (x : @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) ↦ ec33358_12426_1_352.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2 (ec33358_12426_1_346.{ec_u_1, ec_u_2, ec_u_3} R M N h h_2 m x)

@[reducible] noncomputable def ec33358_12426_1_363.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_346.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m (@OfNat.ofNat.{max ec_u_1 ec_u_3} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) (nat_lit 0) (@Zero.toOfNat0.{max ec_u_1 ec_u_3} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) (@AddZero.toZero.{max ec_u_1 ec_u_3} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) (@AddZeroClass.toAddZero.{max ec_u_1 ec_u_3} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) (@AddMonoid.toAddZeroClass.{max ec_u_1 ec_u_3} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) (@AddMonoidAlgebra.instAddMonoid.{ec_u_1, ec_u_3} R N h))))))

@[reducible] noncomputable def ec33358_12426_1_364.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → M → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_352.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2 (ec33358_12426_1_363.{ec_u_1, ec_u_2, ec_u_3} R M N h h_2 m)

@[reducible] noncomputable def ec33358_12426_1_366 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_12426_1_367.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_12426_1_320.{ec_u_1} R h

@[reducible] noncomputable def ec33358_12426_1_368.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_322.{ec_u_3} N h

@[reducible] noncomputable def ec33358_12426_1_369.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_12426_1_321.{ec_u_1} R h

@[reducible] noncomputable def ec33358_12426_1_370 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_12426_1_366 token)

@[reducible] noncomputable def ec33358_12426_1_373.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (m : M) ↦ ec33358_12426_1_325.{ec_u_2} M h m

@[reducible] noncomputable def ec33358_12426_1_375.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → M → N → Prod.{ec_u_2, ec_u_3} M N :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (m : M) ↦ ec33358_12426_1_327.{ec_u_2, ec_u_3} M N m

@[reducible] noncomputable def ec33358_12426_1_378.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ ec33358_12426_1_332.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_379.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_3 + 1) (ec_u_2 + 1)} (Prod.{ec_u_2, ec_u_3} M N) :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_337.{ec_u_2, ec_u_3} M N h h_1

@[reducible] noncomputable def ec33358_12426_1_380.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ ec33358_12426_1_330.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_381.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_3} M N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ ec33358_12426_1_333.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_382.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_3} N → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_336.{ec_u_1, ec_u_3} R N h h_1

@[reducible] noncomputable def ec33358_12426_1_386.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → {β : @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → Type (max (max ec_u_3 ec_u_2) ec_u_1)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_3 ec_u_2) ec_u_1) + 1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → ((x : @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_3 ec_u_2) ec_u_1) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_3 ec_u_2) ec_u_1) + 1} ((x : @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → β x) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @ec33358_12426_1_335.{ec_u_1, ec_u_2, ec_u_3} R M N h

@[reducible] noncomputable def ec33358_12426_1_388.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_339.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1

@[reducible] noncomputable def ec33358_12426_1_390.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_340.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1

@[reducible] noncomputable def ec33358_12426_1_391.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → NonAssocSemiring.{max (max ec_u_2 ec_u_3) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_342.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_392.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_352.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_394.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → FunLike.{max (max (ec_u_1 + 1) (ec_u_2 + 1)) (ec_u_3 + 1), (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_349.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_395.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_353.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_396.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → FunLike.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_350.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_397.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_345.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_398.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → FunLike.{max (max (ec_u_3 + 1) (ec_u_2 + 1)) (ec_u_1 + 1), max (max (ec_u_3 + 1) (ec_u_2 + 1)) (ec_u_1 + 1), max (max (ec_u_3 + 1) (ec_u_2 + 1)) (ec_u_1 + 1)} (@RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_347.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_399.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_344.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_400.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → @RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_341.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_401.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → NonAssocSemiring.{max ec_u_2 ec_u_1 ec_u_3} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_351.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_402.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_346.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m

@[reducible] noncomputable def ec33358_12426_1_403.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_343.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m

@[reducible] noncomputable def ec33358_12426_1_406.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → M → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_364.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2 m

@[reducible] noncomputable def ec33358_12426_1_414.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_402.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m

@[reducible] noncomputable def ec33358_12426_1_415.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_392.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_416.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_3} N → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_382.{ec_u_1, ec_u_3} R N h h_1

@[reducible] noncomputable def ec33358_12426_1_417.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_390.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1

@[reducible] noncomputable def ec33358_12426_1_418.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → FunLike.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_396.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_419.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_392.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_420.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_402.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m

@[reducible] noncomputable def ec33358_12426_1_421.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_395.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_422.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_403.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m

@[reducible] noncomputable def ec33358_12426_1_423.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_399.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_424.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) (x : @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) ↦ ec33358_12426_1_422.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m x

@[reducible] noncomputable def ec33358_12426_1_425.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_419.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_426.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_420.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m

@[reducible] noncomputable def ec33358_12426_1_427.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_3} N → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_416.{ec_u_1, ec_u_3} R N h h_1

@[reducible] noncomputable def ec33358_12426_1_428.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_417.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1

@[reducible] noncomputable def ec33358_12426_1_429.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → FunLike.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_418.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_430.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_419.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_431.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_423.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_432.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_421.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_433.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) ↦ ec33358_12426_1_420.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m

@[reducible] noncomputable def ec33358_12426_1_434.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) (y : @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) ↦ ec33358_12426_1_422.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m y

@[reducible] noncomputable def ec33358_12426_1_435.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) (x : @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) ↦ ec33358_12426_1_424.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m x

@[reducible] noncomputable def ec33358_12426_1_436.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) (m : M) (x y : @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) ↦ ec33358_12426_1_378.{ec_u_1, ec_u_2, ec_u_3} R M N h (ec33358_12426_1_430.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2 (ec33358_12426_1_433.{ec_u_1, ec_u_2, ec_u_3} R M N h h_2 m x)) (ec33358_12426_1_430.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2 (ec33358_12426_1_433.{ec_u_1, ec_u_2, ec_u_3} R M N h h_2 m y))

@[reducible] noncomputable def ec33358_12426_1_437.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) (x y : @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) ↦ ec33358_12426_1_433.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m (@HAdd.hAdd.{max ec_u_1 ec_u_3, max ec_u_1 ec_u_3, max ec_u_1 ec_u_3} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) (@instHAdd.{max ec_u_1 ec_u_3} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) (@AddCommMagma.toAdd.{max ec_u_1 ec_u_3} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) (@AddCommSemigroup.toAddCommMagma.{max ec_u_1 ec_u_3} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) (@AddCommMonoid.toAddCommSemigroup.{max ec_u_1 ec_u_3} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_3} R N h))))) x y)

@[reducible] noncomputable def ec33358_12426_1_438.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) (m : M) (x y : @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) ↦ ec33358_12426_1_106.{ec_u_1, ec_u_2, ec_u_3} R M N h (ec33358_12426_1_80.{ec_u_1, ec_u_2, ec_u_3} R M N h (ec33358_12426_1_432.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (ec33358_12426_1_431.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2 (ec33358_12426_1_435.{ec_u_1, ec_u_2, ec_u_3} R M N h h_2 m x)) (ec33358_12426_1_431.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2 (ec33358_12426_1_434.{ec_u_1, ec_u_2, ec_u_3} R M N h h_2 m y))

@[reducible] noncomputable def ec33358_12426_1_439.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) (m : M) (x y : @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) ↦ ec33358_12426_1_430.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2 (ec33358_12426_1_437.{ec_u_1, ec_u_2, ec_u_3} R M N h h_2 m x y)

@[reducible] noncomputable def ec33358_12426_1_440.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_427.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) (m : M) (x y : @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) ↦ @HAdd.hAdd.{max (max ec_u_1 ec_u_3) ec_u_2, max (max ec_u_1 ec_u_3) ec_u_2, max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_427.{ec_u_1, ec_u_3} R N h h_1)) (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_427.{ec_u_1, ec_u_3} R N h h_1)) (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_427.{ec_u_1, ec_u_3} R N h h_1)) (@instHAdd.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_427.{ec_u_1, ec_u_3} R N h h_1)) (ec33358_12426_1_428.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1)) (ec33358_12426_1_435.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m x) (ec33358_12426_1_434.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 m y)

@[reducible] noncomputable def ec33358_12426_1_444.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_12426_1_369.{ec_u_1} R h

@[reducible] noncomputable def ec33358_12426_1_445.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (m : N) ↦ ec33358_12426_1_368.{ec_u_3} N h m

@[reducible] noncomputable def ec33358_12426_1_446.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → M → N → Prod.{ec_u_2, ec_u_3} M N :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (m : M) ↦ ec33358_12426_1_375.{ec_u_2, ec_u_3} M N m

@[reducible] noncomputable def ec33358_12426_1_447.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (m : M) ↦ ec33358_12426_1_373.{ec_u_2} M h m

@[reducible] noncomputable def ec33358_12426_1_448.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → M → N → Prod.{ec_u_2, ec_u_3} M N :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (m : M) (m_1 : N) ↦ ec33358_12426_1_446.{ec_u_2, ec_u_3} M N m m_1

@[reducible] noncomputable def ec33358_12426_1_449.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_3 + 1) (ec_u_2 + 1)} (Prod.{ec_u_2, ec_u_3} M N) :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_379.{ec_u_2, ec_u_3} M N h h_1

@[reducible] noncomputable def ec33358_12426_1_451.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → M → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (m : M) (m_1 : N) ↦ ec33358_12426_1_87.{ec_u_2, ec_u_3} M N h h_1 (ec33358_12426_1_448.{ec_u_2, ec_u_3} M N m m_1)

@[reducible] noncomputable def ec33358_12426_1_452.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → M → N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (m : M) (m_1 : N) ↦ ec33358_12426_1_71.{ec_u_1, ec_u_2, ec_u_3} R M N h (ec33358_12426_1_448.{ec_u_2, ec_u_3} M N m m_1)

@[reducible] noncomputable def ec33358_12426_1_453 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_12426_1_370 token token_1

@[reducible] noncomputable def ec33358_12426_1_454 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_12426_1_453 token token_1)

@[reducible] noncomputable def ec33358_12426_1_456.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (m : M) ↦ ec33358_12426_1_447.{ec_u_2} M h m

@[reducible] noncomputable def ec33358_12426_1_457.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (m : N) ↦ ec33358_12426_1_445.{ec_u_3} N h m

@[reducible] noncomputable def ec33358_12426_1_458.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_12426_1_444.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_12426_1_459.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → M → N → Prod.{ec_u_2, ec_u_3} M N :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (m : M) (m_1 : N) ↦ ec33358_12426_1_448.{ec_u_2, ec_u_3} M N m m_1

@[reducible] noncomputable def ec33358_12426_1_460.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_3 + 1) (ec_u_2 + 1)} (Prod.{ec_u_2, ec_u_3} M N) :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_449.{ec_u_2, ec_u_3} M N h h_1

@[reducible] noncomputable def ec33358_12426_1_461.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → M → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (m : M) (m_1 : N) ↦ ec33358_12426_1_451.{ec_u_2, ec_u_3} M N h h_1 m m_1

@[reducible] noncomputable def ec33358_12426_1_462.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → M → N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (m : M) (m_1 : N) ↦ ec33358_12426_1_452.{ec_u_1, ec_u_2, ec_u_3} R M N h m m_1

@[reducible] noncomputable def ec33358_12426_1_464 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_12426_1_453 token token_1

@[reducible] noncomputable def ec33358_12426_1_466.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (m : M) ↦ ec33358_12426_1_456.{ec_u_2} M h m

@[reducible] noncomputable def ec33358_12426_1_467.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (m : N) ↦ ec33358_12426_1_457.{ec_u_3} N h m

@[reducible] noncomputable def ec33358_12426_1_468 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_12426_1_454 token token_1 token_2

@[reducible] noncomputable def ec33358_12426_1_469.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_12426_1_458.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_12426_1_471.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_3 + 1) (ec_u_2 + 1)} (Prod.{ec_u_2, ec_u_3} M N) :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ ec33358_12426_1_460.{ec_u_2, ec_u_3} M N h h_1

@[reducible] noncomputable def ec33358_12426_1_472.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → M → N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (m : M) (m_1 : N) ↦ ec33358_12426_1_462.{ec_u_1, ec_u_2, ec_u_3} R M N h m m_1

@[reducible] noncomputable def ec33358_12426_1_473.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → M → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) (m : M) (m_1 : N) ↦ ec33358_12426_1_461.{ec_u_2, ec_u_3} M N h h_1 m m_1

end

@[reducible] noncomputable def ec33358_14490_1_0 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec33358_14490_1_1 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_14490_1_2.{ec_u_1, ec_u_2, ec_u_3} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (R : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (NonAssocSemiring.{max ec_u_1 ec_u_2} R) fun [inst : NonAssocSemiring.{max ec_u_1 ec_u_2} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} R) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_2 ec_u_3) + 2} (Type (max ec_u_2 ec_u_3)) fun (S : Type (max ec_u_2 ec_u_3)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_2 ec_u_3) + 1} (NonAssocSemiring.{max ec_u_2 ec_u_3} S) fun [inst_2 : NonAssocSemiring.{max ec_u_2 ec_u_3} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_2 ec_u_3) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_2 ec_u_3) + 1} S) fun [inst_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_2 ec_u_3) + 1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{max ((max ec_u_1 ec_u_2) + 1) ((max ec_u_2 ec_u_3) + 1)} (@RingHom.{max ec_u_1 ec_u_2, max ec_u_2 ec_u_3} R S inst inst_2) (@OAI.NumberTheory.Transcendence.Effective.repRingHom.{max ec_u_1 ec_u_2, max ec_u_2 ec_u_3} R S inst inst_2 inst_1 inst_3) fun (f : @RingHom.{max ec_u_1 ec_u_2, max ec_u_2 ec_u_3} R S inst inst_2) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max ((max ec_u_1 ec_u_2) + 1) ((max ec_u_2 ec_u_3) + 1)} (R → S) (@OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_2 ec_u_3} R (fun (a : R) ↦ S) inst_1 fun (x : R) ↦ inst_3) (@DFunLike.coe.{max ((max ec_u_1 ec_u_2) + 1) ((max ec_u_2 ec_u_3) + 1), (max ec_u_1 ec_u_2) + 1, (max ec_u_2 ec_u_3) + 1} (@RingHom.{max ec_u_1 ec_u_2, max ec_u_2 ec_u_3} R S inst inst_2) R (fun (x : R) ↦ S) (@RingHom.instFunLike.{max ec_u_1 ec_u_2, max ec_u_2 ec_u_3} R S inst inst_2) f)

@[reducible] noncomputable def ec33358_14490_1_3.{ec_u_2, ec_u_3, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_2 ec_u_3) + 2} (Type (max ec_u_2 ec_u_3)) fun (R : Type (max ec_u_2 ec_u_3)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_2 ec_u_3) + 1} (NonAssocSemiring.{max ec_u_2 ec_u_3} R) fun [inst : NonAssocSemiring.{max ec_u_2 ec_u_3} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_2 ec_u_3) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_2 ec_u_3) + 1} R) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_2 ec_u_3) + 1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (S : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (NonAssocSemiring.{max ec_u_1 ec_u_2} S) fun [inst_2 : NonAssocSemiring.{max ec_u_1 ec_u_2} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} S) fun [inst_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{max ((max ec_u_2 ec_u_3) + 1) ((max ec_u_1 ec_u_2) + 1)} (@RingHom.{max ec_u_2 ec_u_3, max ec_u_1 ec_u_2} R S inst inst_2) (@OAI.NumberTheory.Transcendence.Effective.repRingHom.{max ec_u_2 ec_u_3, max ec_u_1 ec_u_2} R S inst inst_2 inst_1 inst_3) fun (f : @RingHom.{max ec_u_2 ec_u_3, max ec_u_1 ec_u_2} R S inst inst_2) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max ((max ec_u_2 ec_u_3) + 1) ((max ec_u_1 ec_u_2) + 1)} (R → S) (@OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_2 ec_u_3) + 1, max ec_u_1 ec_u_2} R (fun (a : R) ↦ S) inst_1 fun (x : R) ↦ inst_3) (@DFunLike.coe.{max ((max ec_u_2 ec_u_3) + 1) ((max ec_u_1 ec_u_2) + 1), (max ec_u_2 ec_u_3) + 1, (max ec_u_1 ec_u_2) + 1} (@RingHom.{max ec_u_2 ec_u_3, max ec_u_1 ec_u_2} R S inst inst_2) R (fun (x : R) ↦ S) (@RingHom.instFunLike.{max ec_u_2 ec_u_3, max ec_u_1 ec_u_2} R S inst inst_2) f)

@[reducible] noncomputable def ec33358_14490_1_6.{ec_u_1, ec_u_3} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (R : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Mul.{ec_u_1} R) fun [inst : Mul.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Add.{ec_u_1} R) fun [inst_1 : Add.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 2} (Type ec_u_3) fun (S : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (Mul.{ec_u_3} S) fun [inst_3 : Mul.{ec_u_3} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (Add.{ec_u_3} S) fun [inst_4 : Add.{ec_u_3} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) fun [inst_5 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{max (ec_u_1 + 1) (ec_u_3 + 1)} (@RingEquiv.{ec_u_1, ec_u_3} R S inst inst_3 inst_1 inst_4) (@OAI.NumberTheory.Transcendence.Effective.repRingEquiv.{ec_u_1, ec_u_3} R S inst inst_1 inst_3 inst_4 inst_2 inst_5) fun (e : @RingEquiv.{ec_u_1, ec_u_3} R S inst inst_3 inst_1 inst_4) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_1 + 1) (ec_u_3 + 1)} (@RingEquiv.{ec_u_3, ec_u_1} S R inst_3 inst inst_4 inst_1) (@OAI.NumberTheory.Transcendence.Effective.repRingEquiv.{ec_u_3, ec_u_1} S R inst_3 inst_4 inst inst_1 inst_5 inst_2) (@RingEquiv.symm.{ec_u_1, ec_u_3} R S inst inst_3 inst_1 inst_4 e)

end OAI.NumberTheory.Transcendence.Effective.Mv
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ContactReading_Transfer
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring contact costs

Transfer of the formula for `ContactReading` gives an internal cost
bound. For quoted data and a tuple of externally finite length, the
external contact test implies the internal condition. If an extension
to the valuation ring specializes into the divisor, the test succeeds.
These implications give `Geometry.ContactCost` at the external point.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.EffectiveVojta.ContactReading

open ManySortedModel

universe u
variable {C : Type u} {M : ManySortedModel C}
variable {F : Fam C} [∀ c, Field (F c)] [∀ c, NumberField (F c)]

namespace Internal

variable (v : M.Place F)

variable (F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_2977_1_554.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) (proj : Bool) (ys zs : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) {β : Prop}, @Eq.{1} Prop (@ite.{1} Prop (@Eq.{1} Bool proj Bool.true) (ec99355_2977_1_356 proj) (@Exists.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ And (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) a (ec99355_2977_1_551.{ec_u} C F ec_h0 c)) (And (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (@List.map.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (fun (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec99355_2977_1_374.{ec_u} C F ec_h0 c)))) a x) ys)) (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (ec99355_2977_1_534.{ec_u} C F ec_h0 c)))) (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs ys)) β → β → @ite.{1} Prop (@Eq.{1} Bool proj Bool.true) (ec99355_2977_1_356 proj) (@Exists.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ And (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) a (ec99355_2977_1_551.{ec_u} C F ec_h0 c)) (And (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (@List.map.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (fun (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec99355_2977_1_374.{ec_u} C F ec_h0 c)))) a x) ys)) (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (ec99355_2977_1_534.{ec_u} C F ec_h0 c)))) (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs ys) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) (proj : Bool) (ys zs : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @Eq.mpr.{0} (@ite.{1} Prop (@Eq.{1} Bool proj Bool.true) (ec99355_2977_1_356 proj) (@Exists.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ And (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) a (ec99355_2977_1_551.{ec_u} C F ec_h0 c)) (And (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (@List.map.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (fun (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec99355_2977_1_374.{ec_u} C F ec_h0 c)))) a x) ys)) (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (ec99355_2977_1_534.{ec_u} C F ec_h0 c)))) (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs ys))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_2977_1_565.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) (proj : Bool) (ys zs : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) {β : Prop}, @Eq.{1} Prop (@ite.{1} Prop (@Eq.{1} Bool proj Bool.true) (ec99355_2977_1_356 proj) (@Exists.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ And (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) a (ec99355_2977_1_551.{ec_u} C F ec_h0 c)) (And (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (@List.map.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (fun (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec99355_2977_1_374.{ec_u} C F ec_h0 c)))) a x) ys)) (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (ec99355_2977_1_534.{ec_u} C F ec_h0 c)))) (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs ys)) β → β → @ite.{1} Prop (@Eq.{1} Bool proj Bool.true) (ec99355_2977_1_356 proj) (@Exists.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ And (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) a (ec99355_2977_1_551.{ec_u} C F ec_h0 c)) (And (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (@List.map.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (fun (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec99355_2977_1_374.{ec_u} C F ec_h0 c)))) a x) ys)) (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (ec99355_2977_1_534.{ec_u} C F ec_h0 c)))) (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs ys) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) (proj : Bool) (ys zs : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @ec99355_2977_1_554.{ec_u} C F ec_h0 c proj ys zs

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_2977_1_571.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) (proj : Bool) (ys zs : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) {β : Prop}, @Eq.{1} Prop (@ite.{1} Prop (@Eq.{1} Bool proj Bool.true) (ec99355_2977_1_356 proj) (@Exists.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ And (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) a (ec99355_2977_1_551.{ec_u} C F ec_h0 c)) (And (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (@List.map.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (fun (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec99355_2977_1_374.{ec_u} C F ec_h0 c)))) a x) ys)) (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (ec99355_2977_1_534.{ec_u} C F ec_h0 c)))) (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs ys)) β → β → @ite.{1} Prop (@Eq.{1} Bool proj Bool.true) (ec99355_2977_1_356 proj) (@Exists.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) fun (a : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ And (@Ne.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) a (ec99355_2977_1_551.{ec_u} C F ec_h0 c)) (And (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (@List.map.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (fun (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec99355_2977_1_374.{ec_u} C F ec_h0 c)))) a x) ys)) (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs (ec99355_2977_1_534.{ec_u} C F ec_h0 c)))) (@Eq.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) zs ys) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) (proj : Bool) (ys zs : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @ec99355_2977_1_565.{ec_u} C F ec_h0 c proj ys zs

end Internal

end OAI.NumberTheory.EffectiveVojta.ContactReading
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HeightReading_Transfer
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transferring height bounds

Transfer of the coordinate recipes and their realization promise
identify the local maxima with costs on generated line bundles.
Subtraction and descent from the proper lift give an adelic bound for
the specified line bundle at the external point.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.HeightReading

open AlgebraicGeometry CategoryTheory
open ManySortedModel Geometry

universe u
variable {C : Type u} (F : Fam C)
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)]

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_239.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ (r s : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec31920_3696_1_46.{ec_u} C)) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F)) (h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightReading.{ec_u} C M F ec_h0 ec_h1 (ec31920_3696_1_236.{ec_u} C M r s) β xs h → @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) fun (p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) ↦ @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) fun (n : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.HeightReading.Test.{ec_u} C M F ec_h0 ec_h1 r β xs p) (And (@OAI.NumberTheory.EffectiveVojta.HeightReading.Test.{ec_u} C M F ec_h0 ec_h1 s β xs n) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) h (@HSub.hSub.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@instHSub.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instSubTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) fun (c : C) ↦ Real.instSub)) p n)))) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] {Y : AlgebraicGeometry.Scheme.{0}} {G : OAI.NumberTheory.EffectiveVojta.Generator Y} {r : OAI.NumberTheory.EffectiveVojta.Recipe} {β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)} {y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))} {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @LE.le.{0} (Set.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))) (@Set.instLE.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))) (@OAI.NumberTheory.EffectiveVojta.Recipe.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_224.{ec_u} C F M inst ec_h0 (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)) r β xs) (@OAI.NumberTheory.EffectiveVojta.Generator.valueLists Y G (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) y) → @OAI.NumberTheory.EffectiveVojta.HeightReading.Test.{ec_u} C M F ec_h0 ec_h1 (ec31920_3696_1_221.{ec_u} C M r) β (ec31920_3696_1_225.{ec_u} C F M xs) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{ec_u} C M inst F ec_h0 ec_h1 inst_1 Y y (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G) h) → (∀ (x y : OAI.NumberTheory.EffectiveVojta.Recipe), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec31920_3696_1_50.{ec_u} C)) (ec31920_3696_1_52.{ec_u} C M (ec31920_3696_1_9 x y)) (ec31920_3696_1_236.{ec_u} C M (ec31920_3696_1_221.{ec_u} C M x) (ec31920_3696_1_221.{ec_u} C M y))) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] {K : Type} [inst_2 : Field.{0} K] [inst_3 : @Algebra.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_234.{ec_u} C F M (ec31920_3696_1_223.{ec_u} C F M inst (ec31920_3696_1_222.{ec_u} C F ec_h0) (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))))] {Y X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2))} {L : AlgebraicGeometry.Scheme.Modules.{0} X} {f : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) Y X} [@AlgebraicGeometry.IsProper.{0} Y X f] {a : @OAI.NumberTheory.EffectiveVojta.Patch X K (@Field.toCommRing.{0} K inst_2) π} {α : K} {d : OAI.NumberTheory.EffectiveVojta.HeightCode} {P : @OAI.NumberTheory.EffectiveVojta.Presentation Y (@OAI.NumberTheory.Vojta.pb X Y f L)}, @OAI.NumberTheory.EffectiveVojta.Presentation.Realizes X Y K inst_2 π (@OAI.NumberTheory.Vojta.pb X Y f L) P f a α d → ∀ (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) π (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y)) (@AlgebraicGeometry.Sp.pt.{0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toCommRing.{0} K inst_2) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_234.{ec_u} C F M (ec31920_3696_1_223.{ec_u} C F M inst (ec31920_3696_1_222.{ec_u} C F ec_h0) (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))))) inst_3)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X) (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec31920_3696_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X K (@Field.toCommRing.{0} K inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_228.{ec_u} C F M (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_238.{ec_u} C F ec_h0 M (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_230.{ec_u} C F M (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_229.{ec_u} C F M (ec31920_3696_1_232.{ec_u} C F M (ec31920_3696_1_224.{ec_u} C F M inst ec_h0 (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_231.{ec_u} C F M (ec31920_3696_1_224.{ec_u} C F M inst ec_h0 (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y)) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightReading.{ec_u} C M F ec_h0 ec_h1 (ec31920_3696_1_51.{ec_u} C M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_234.{ec_u} C F M (ec31920_3696_1_223.{ec_u} C F M inst (ec31920_3696_1_222.{ec_u} C F ec_h0) (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))))))) K (fun (x : K) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@RingHom.instFunLike.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_234.{ec_u} C F M (ec31920_3696_1_223.{ec_u} C F M inst (ec31920_3696_1_222.{ec_u} C F ec_h0) (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))))))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_234.{ec_u} C F M (ec31920_3696_1_223.{ec_u} C F M inst (ec31920_3696_1_222.{ec_u} C F ec_h0) (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))))) inst_3) α) (ec31920_3696_1_225.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Patch.coord X K (@Field.toCommRing.{0} K inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_228.{ec_u} C F M (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_238.{ec_u} C F ec_h0 M (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_230.{ec_u} C F M (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_229.{ec_u} C F M (ec31920_3696_1_232.{ec_u} C F M (ec31920_3696_1_224.{ec_u} C F M inst ec_h0 (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_231.{ec_u} C F M (ec31920_3696_1_224.{ec_u} C F M inst ec_h0 (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y))) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{ec_u} C M inst F ec_h0 ec_h1 inst_1 X (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y) L h :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ (r s : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec31920_3696_1_46.{ec_u} C)) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F)) (h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightReading.{ec_u} C M F ec_h0 ec_h1 (ec31920_3696_1_236.{ec_u} C M r s) β xs h → @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) fun (p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) ↦ @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) fun (n : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.HeightReading.Test.{ec_u} C M F ec_h0 ec_h1 r β xs p) (And (@OAI.NumberTheory.EffectiveVojta.HeightReading.Test.{ec_u} C M F ec_h0 ec_h1 s β xs n) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) h (@HSub.hSub.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@instHSub.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instSubTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) fun (c : C) ↦ Real.instSub)) p n)))) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] {Y : AlgebraicGeometry.Scheme.{0}} {G : OAI.NumberTheory.EffectiveVojta.Generator Y} {r : OAI.NumberTheory.EffectiveVojta.Recipe} {β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)} {y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))} {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @LE.le.{0} (Set.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))) (@Set.instLE.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))) (@OAI.NumberTheory.EffectiveVojta.Recipe.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_224.{ec_u} C F M inst ec_h0 (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)) r β xs) (@OAI.NumberTheory.EffectiveVojta.Generator.valueLists Y G (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) y) → @OAI.NumberTheory.EffectiveVojta.HeightReading.Test.{ec_u} C M F ec_h0 ec_h1 (ec31920_3696_1_221.{ec_u} C M r) β (ec31920_3696_1_225.{ec_u} C F M xs) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{ec_u} C M inst F ec_h0 ec_h1 inst_1 Y y (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G) h) → (∀ (x y : OAI.NumberTheory.EffectiveVojta.Recipe), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec31920_3696_1_50.{ec_u} C)) (ec31920_3696_1_52.{ec_u} C M (ec31920_3696_1_9 x y)) (ec31920_3696_1_236.{ec_u} C M (ec31920_3696_1_221.{ec_u} C M x) (ec31920_3696_1_221.{ec_u} C M y))) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] {K : Type} [inst_2 : Field.{0} K] [inst_3 : @Algebra.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_234.{ec_u} C F M (ec31920_3696_1_223.{ec_u} C F M inst (ec31920_3696_1_222.{ec_u} C F ec_h0) (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))))] {Y X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2))} {L : AlgebraicGeometry.Scheme.Modules.{0} X} {f : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) Y X} [@AlgebraicGeometry.IsProper.{0} Y X f] {a : @OAI.NumberTheory.EffectiveVojta.Patch X K (@Field.toCommRing.{0} K inst_2) π} {α : K} {d : OAI.NumberTheory.EffectiveVojta.HeightCode} {P : @OAI.NumberTheory.EffectiveVojta.Presentation Y (@OAI.NumberTheory.Vojta.pb X Y f L)}, @OAI.NumberTheory.EffectiveVojta.Presentation.Realizes X Y K inst_2 π (@OAI.NumberTheory.Vojta.pb X Y f L) P f a α d → ∀ (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) π (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y)) (@AlgebraicGeometry.Sp.pt.{0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toCommRing.{0} K inst_2) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_234.{ec_u} C F M (ec31920_3696_1_223.{ec_u} C F M inst (ec31920_3696_1_222.{ec_u} C F ec_h0) (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))))) inst_3)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X) (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec31920_3696_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X K (@Field.toCommRing.{0} K inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_228.{ec_u} C F M (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_238.{ec_u} C F ec_h0 M (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_230.{ec_u} C F M (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_229.{ec_u} C F M (ec31920_3696_1_232.{ec_u} C F M (ec31920_3696_1_224.{ec_u} C F M inst ec_h0 (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_231.{ec_u} C F M (ec31920_3696_1_224.{ec_u} C F M inst ec_h0 (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y)) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightReading.{ec_u} C M F ec_h0 ec_h1 (ec31920_3696_1_51.{ec_u} C M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_234.{ec_u} C F M (ec31920_3696_1_223.{ec_u} C F M inst (ec31920_3696_1_222.{ec_u} C F ec_h0) (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))))))) K (fun (x : K) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@RingHom.instFunLike.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_234.{ec_u} C F M (ec31920_3696_1_223.{ec_u} C F M inst (ec31920_3696_1_222.{ec_u} C F ec_h0) (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))))))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_234.{ec_u} C F M (ec31920_3696_1_223.{ec_u} C F M inst (ec31920_3696_1_222.{ec_u} C F ec_h0) (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))))) inst_3) α) (ec31920_3696_1_225.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Patch.coord X K (@Field.toCommRing.{0} K inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_228.{ec_u} C F M (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_238.{ec_u} C F ec_h0 M (ec31920_3696_1_237.{ec_u} C F ec_h0 M (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_230.{ec_u} C F M (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_229.{ec_u} C F M (ec31920_3696_1_232.{ec_u} C F M (ec31920_3696_1_224.{ec_u} C F M inst ec_h0 (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_231.{ec_u} C F M (ec31920_3696_1_224.{ec_u} C F M inst ec_h0 (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y))) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{ec_u} C M inst F ec_h0 ec_h1 inst_1 X (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_226.{ec_u} C F M inst (ec31920_3696_1_227.{ec_u} C F ec_h0) (ec31920_3696_1_233.{ec_u} C F ec_h0 M (ec31920_3696_1_235.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y) L h) (ec31920_3696_1_220.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_240.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Recipe → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Recipe ec31920_3696_1_43 ec31920_3696_1_37) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_3696_1_49.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_241.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F inst → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_242.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M F inst → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_243.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_244.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_3696_1_21.{ec_u} C F ec_h0

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_245.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M F inst → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_246.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_3696_1_17.{ec_u} C F ec_h0

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_247.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_248.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @ValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst) (@instIsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ValuationRing.of_field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_249.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @IsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @instIsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_250.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {inst : CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)} {inst_1 : @IsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst))}, @ValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst inst_1 → @PreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ValuationRing.toPreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_251.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M F fun (c : C) ↦ @Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_252.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_253.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), Nontrivial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @PreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)))) → @IsLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ValuationRing.isLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_254.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_255.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M F (ec31920_3696_1_246.{ec_u} C F ec_h0) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M F fun (c : C) ↦ @CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec31920_3696_1_246.{ec_u} C F ec_h0 c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.toSemiringLaws.{ec_u} C M F (ec31920_3696_1_246.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_256.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M F (ec31920_3696_1_244.{ec_u} C F ec_h0) → Nontrivial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws.{ec_u} C M F (ec31920_3696_1_244.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_257.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] {Y : AlgebraicGeometry.Scheme.{0}} {G : OAI.NumberTheory.EffectiveVojta.Generator Y} {r : OAI.NumberTheory.EffectiveVojta.Recipe} {β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)} {y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))} {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @LE.le.{0} (Set.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))) (@Set.instLE.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))) (@OAI.NumberTheory.EffectiveVojta.Recipe.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_241.{ec_u} C F M inst ec_h0 (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)) r β xs) (@OAI.NumberTheory.EffectiveVojta.Generator.valueLists Y G (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) y) → @OAI.NumberTheory.EffectiveVojta.HeightReading.Test.{ec_u} C M F ec_h0 ec_h1 (ec31920_3696_1_240.{ec_u} C M r) β (ec31920_3696_1_243.{ec_u} C F M xs) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{ec_u} C M inst F ec_h0 ec_h1 inst_1 Y y (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G) h) → (∀ (x y : OAI.NumberTheory.EffectiveVojta.Recipe), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec31920_3696_1_50.{ec_u} C)) (ec31920_3696_1_52.{ec_u} C M (ec31920_3696_1_9 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec31920_3696_1_46.{ec_u} C) (ec31920_3696_1_46.{ec_u} C) (ec31920_3696_1_240.{ec_u} C M x) (ec31920_3696_1_240.{ec_u} C M y))) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] {K : Type} [inst_2 : Field.{0} K] [inst_3 : @Algebra.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_252.{ec_u} C F M (ec31920_3696_1_245.{ec_u} C F M inst (ec31920_3696_1_244.{ec_u} C F ec_h0) (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))))] {Y X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2))} {L : AlgebraicGeometry.Scheme.Modules.{0} X} {f : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) Y X} [@AlgebraicGeometry.IsProper.{0} Y X f] {a : @OAI.NumberTheory.EffectiveVojta.Patch X K (@Field.toCommRing.{0} K inst_2) π} {α : K} {d : OAI.NumberTheory.EffectiveVojta.HeightCode} {P : @OAI.NumberTheory.EffectiveVojta.Presentation Y (@OAI.NumberTheory.Vojta.pb X Y f L)}, @OAI.NumberTheory.EffectiveVojta.Presentation.Realizes X Y K inst_2 π (@OAI.NumberTheory.Vojta.pb X Y f L) P f a α d → ∀ (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) π (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y)) (@AlgebraicGeometry.Sp.pt.{0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toCommRing.{0} K inst_2) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_252.{ec_u} C F M (ec31920_3696_1_245.{ec_u} C F M inst (ec31920_3696_1_244.{ec_u} C F ec_h0) (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))))) inst_3)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X) (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec31920_3696_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X K (@Field.toCommRing.{0} K inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_253.{ec_u} C F M (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_256.{ec_u} C F ec_h0 M (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_250.{ec_u} C F M (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_249.{ec_u} C F M (ec31920_3696_1_247.{ec_u} C F M (ec31920_3696_1_241.{ec_u} C F M inst ec_h0 (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_248.{ec_u} C F M (ec31920_3696_1_241.{ec_u} C F M inst ec_h0 (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y)) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightReading.{ec_u} C M F ec_h0 ec_h1 (ec31920_3696_1_51.{ec_u} C M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_252.{ec_u} C F M (ec31920_3696_1_245.{ec_u} C F M inst (ec31920_3696_1_244.{ec_u} C F ec_h0) (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))))))) K (fun (x : K) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@RingHom.instFunLike.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_252.{ec_u} C F M (ec31920_3696_1_245.{ec_u} C F M inst (ec31920_3696_1_244.{ec_u} C F ec_h0) (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))))))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_252.{ec_u} C F M (ec31920_3696_1_245.{ec_u} C F M inst (ec31920_3696_1_244.{ec_u} C F ec_h0) (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))))) inst_3) α) (ec31920_3696_1_243.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Patch.coord X K (@Field.toCommRing.{0} K inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_253.{ec_u} C F M (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_256.{ec_u} C F ec_h0 M (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_250.{ec_u} C F M (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_249.{ec_u} C F M (ec31920_3696_1_247.{ec_u} C F M (ec31920_3696_1_241.{ec_u} C F M inst ec_h0 (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_248.{ec_u} C F M (ec31920_3696_1_241.{ec_u} C F M inst ec_h0 (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y))) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{ec_u} C M inst F ec_h0 ec_h1 inst_1 X (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y) L h :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (r s : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec31920_3696_1_46.{ec_u} C)) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F)) (h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightReading.{ec_u} C M F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec31920_3696_1_46.{ec_u} C) (ec31920_3696_1_46.{ec_u} C) r s) β xs h → @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) fun (p : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) ↦ @Exists.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) fun (n : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) ↦ And (@OAI.NumberTheory.EffectiveVojta.HeightReading.Test.{ec_u} C M F ec_h0 ec_h1 r β xs p) (And (@OAI.NumberTheory.EffectiveVojta.HeightReading.Test.{ec_u} C M F ec_h0 ec_h1 s β xs n) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) h (@HSub.hSub.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@instHSub.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instSubTyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) fun (c : C) ↦ Real.instSub)) p n)))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] {Y : AlgebraicGeometry.Scheme.{0}} {G : OAI.NumberTheory.EffectiveVojta.Generator Y} {r : OAI.NumberTheory.EffectiveVojta.Recipe} {β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)} {y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))} {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @LE.le.{0} (Set.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))) (@Set.instLE.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))) (@OAI.NumberTheory.EffectiveVojta.Recipe.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_241.{ec_u} C F M inst ec_h0 (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)) r β xs) (@OAI.NumberTheory.EffectiveVojta.Generator.valueLists Y G (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) y) → @OAI.NumberTheory.EffectiveVojta.HeightReading.Test.{ec_u} C M F ec_h0 ec_h1 (ec31920_3696_1_240.{ec_u} C M r) β (ec31920_3696_1_243.{ec_u} C F M xs) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{ec_u} C M inst F ec_h0 ec_h1 inst_1 Y y (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G) h) → (∀ (x y : OAI.NumberTheory.EffectiveVojta.Recipe), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec31920_3696_1_50.{ec_u} C)) (ec31920_3696_1_52.{ec_u} C M (ec31920_3696_1_9 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec31920_3696_1_46.{ec_u} C) (ec31920_3696_1_46.{ec_u} C) (ec31920_3696_1_240.{ec_u} C M x) (ec31920_3696_1_240.{ec_u} C M y))) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] {K : Type} [inst_2 : Field.{0} K] [inst_3 : @Algebra.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_252.{ec_u} C F M (ec31920_3696_1_245.{ec_u} C F M inst (ec31920_3696_1_244.{ec_u} C F ec_h0) (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))))] {Y X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2))} {L : AlgebraicGeometry.Scheme.Modules.{0} X} {f : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) Y X} [@AlgebraicGeometry.IsProper.{0} Y X f] {a : @OAI.NumberTheory.EffectiveVojta.Patch X K (@Field.toCommRing.{0} K inst_2) π} {α : K} {d : OAI.NumberTheory.EffectiveVojta.HeightCode} {P : @OAI.NumberTheory.EffectiveVojta.Presentation Y (@OAI.NumberTheory.Vojta.pb X Y f L)}, @OAI.NumberTheory.EffectiveVojta.Presentation.Realizes X Y K inst_2 π (@OAI.NumberTheory.Vojta.pb X Y f L) P f a α d → ∀ (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) π (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y)) (@AlgebraicGeometry.Sp.pt.{0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toCommRing.{0} K inst_2) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_252.{ec_u} C F M (ec31920_3696_1_245.{ec_u} C F M inst (ec31920_3696_1_244.{ec_u} C F ec_h0) (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))))) inst_3)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X) (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec31920_3696_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X K (@Field.toCommRing.{0} K inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_253.{ec_u} C F M (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_256.{ec_u} C F ec_h0 M (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_250.{ec_u} C F M (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_249.{ec_u} C F M (ec31920_3696_1_247.{ec_u} C F M (ec31920_3696_1_241.{ec_u} C F M inst ec_h0 (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_248.{ec_u} C F M (ec31920_3696_1_241.{ec_u} C F M inst ec_h0 (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y)) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightReading.{ec_u} C M F ec_h0 ec_h1 (ec31920_3696_1_51.{ec_u} C M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_252.{ec_u} C F M (ec31920_3696_1_245.{ec_u} C F M inst (ec31920_3696_1_244.{ec_u} C F ec_h0) (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))))))) K (fun (x : K) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@RingHom.instFunLike.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_252.{ec_u} C F M (ec31920_3696_1_245.{ec_u} C F M inst (ec31920_3696_1_244.{ec_u} C F ec_h0) (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))))))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_252.{ec_u} C F M (ec31920_3696_1_245.{ec_u} C F M inst (ec31920_3696_1_244.{ec_u} C F ec_h0) (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))))) inst_3) α) (ec31920_3696_1_243.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Patch.coord X K (@Field.toCommRing.{0} K inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_253.{ec_u} C F M (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_256.{ec_u} C F ec_h0 M (ec31920_3696_1_255.{ec_u} C F ec_h0 M (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_250.{ec_u} C F M (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_249.{ec_u} C F M (ec31920_3696_1_247.{ec_u} C F M (ec31920_3696_1_241.{ec_u} C F M inst ec_h0 (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_248.{ec_u} C F M (ec31920_3696_1_241.{ec_u} C F M inst ec_h0 (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y))) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{ec_u} C M inst F ec_h0 ec_h1 inst_1 X (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_242.{ec_u} C F M inst (ec31920_3696_1_246.{ec_u} C F ec_h0) (ec31920_3696_1_251.{ec_u} C F ec_h0 M (ec31920_3696_1_254.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y) L h) (@OAI.NumberTheory.EffectiveVojta.HeightReading.unpack.{ec_u} C F ec_h0 ec_h1) (ec31920_3696_1_239.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_258.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M F inst → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_259.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_3696_1_17.{ec_u} C F ec_h0

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_260.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M F fun (c : C) ↦ @Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_261.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_262.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Recipe → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Recipe ec31920_3696_1_43 ec31920_3696_1_37) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_3696_1_49.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_263.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_3696_1_21.{ec_u} C F ec_h0

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_264.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M F inst → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_265.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M F inst → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_266.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_3696_1_17.{ec_u} C F ec_h0

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_267.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F inst → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_268.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {inst : CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)} {inst_1 : @IsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst))}, @ValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst inst_1 → @PreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ValuationRing.toPreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_269.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @IsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @instIsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_270.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_271.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @ValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst) (@instIsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ValuationRing.of_field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_272.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M F fun (c : C) ↦ @Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_273.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_274.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), Nontrivial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @PreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)))) → @IsLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ValuationRing.isLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_275.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_276.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M F (ec31920_3696_1_263.{ec_u} C F ec_h0) → Nontrivial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws.{ec_u} C M F (ec31920_3696_1_263.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_277.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M F (ec31920_3696_1_266.{ec_u} C F ec_h0) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M F fun (c : C) ↦ @CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec31920_3696_1_266.{ec_u} C F ec_h0 c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.toSemiringLaws.{ec_u} C M F (ec31920_3696_1_266.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_278.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ (x y : OAI.NumberTheory.EffectiveVojta.Recipe), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec31920_3696_1_50.{ec_u} C)) (ec31920_3696_1_52.{ec_u} C M (ec31920_3696_1_9 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec31920_3696_1_46.{ec_u} C) (ec31920_3696_1_46.{ec_u} C) (ec31920_3696_1_262.{ec_u} C M x) (ec31920_3696_1_262.{ec_u} C M y))) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] {K : Type} [inst_2 : Field.{0} K] [inst_3 : @Algebra.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_273.{ec_u} C F M (ec31920_3696_1_265.{ec_u} C F M inst (ec31920_3696_1_263.{ec_u} C F ec_h0) (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))))] {Y X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2))} {L : AlgebraicGeometry.Scheme.Modules.{0} X} {f : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) Y X} [@AlgebraicGeometry.IsProper.{0} Y X f] {a : @OAI.NumberTheory.EffectiveVojta.Patch X K (@Field.toCommRing.{0} K inst_2) π} {α : K} {d : OAI.NumberTheory.EffectiveVojta.HeightCode} {P : @OAI.NumberTheory.EffectiveVojta.Presentation Y (@OAI.NumberTheory.Vojta.pb X Y f L)}, @OAI.NumberTheory.EffectiveVojta.Presentation.Realizes X Y K inst_2 π (@OAI.NumberTheory.Vojta.pb X Y f L) P f a α d → ∀ (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) π (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y)) (@AlgebraicGeometry.Sp.pt.{0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toCommRing.{0} K inst_2) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_273.{ec_u} C F M (ec31920_3696_1_265.{ec_u} C F M inst (ec31920_3696_1_263.{ec_u} C F ec_h0) (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))))) inst_3)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X) (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec31920_3696_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X K (@Field.toCommRing.{0} K inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_274.{ec_u} C F M (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_276.{ec_u} C F ec_h0 M (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_268.{ec_u} C F M (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_269.{ec_u} C F M (ec31920_3696_1_270.{ec_u} C F M (ec31920_3696_1_267.{ec_u} C F M inst ec_h0 (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_271.{ec_u} C F M (ec31920_3696_1_267.{ec_u} C F M inst ec_h0 (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y)) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightReading.{ec_u} C M F ec_h0 ec_h1 (ec31920_3696_1_51.{ec_u} C M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_273.{ec_u} C F M (ec31920_3696_1_265.{ec_u} C F M inst (ec31920_3696_1_263.{ec_u} C F ec_h0) (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))))))) K (fun (x : K) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@RingHom.instFunLike.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_273.{ec_u} C F M (ec31920_3696_1_265.{ec_u} C F M inst (ec31920_3696_1_263.{ec_u} C F ec_h0) (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))))))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_273.{ec_u} C F M (ec31920_3696_1_265.{ec_u} C F M inst (ec31920_3696_1_263.{ec_u} C F ec_h0) (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))))) inst_3) α) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F (@OAI.NumberTheory.EffectiveVojta.Patch.coord X K (@Field.toCommRing.{0} K inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_274.{ec_u} C F M (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_276.{ec_u} C F ec_h0 M (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_268.{ec_u} C F M (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_269.{ec_u} C F M (ec31920_3696_1_270.{ec_u} C F M (ec31920_3696_1_267.{ec_u} C F M inst ec_h0 (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_271.{ec_u} C F M (ec31920_3696_1_267.{ec_u} C F M inst ec_h0 (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y))) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{ec_u} C M inst F ec_h0 ec_h1 inst_1 X (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y) L h :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] {Y : AlgebraicGeometry.Scheme.{0}} {G : OAI.NumberTheory.EffectiveVojta.Generator Y} {r : OAI.NumberTheory.EffectiveVojta.Recipe} {β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)} {y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_258.{ec_u} C F M inst (ec31920_3696_1_259.{ec_u} C F ec_h0) (ec31920_3696_1_260.{ec_u} C F ec_h0 M (ec31920_3696_1_261.{ec_u} C F ec_h0 ec_h1 M inst_1)))} {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @LE.le.{0} (Set.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))) (@Set.instLE.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))) (@OAI.NumberTheory.EffectiveVojta.Recipe.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 (ec31920_3696_1_261.{ec_u} C F ec_h0 ec_h1 M inst_1)) r β xs) (@OAI.NumberTheory.EffectiveVojta.Generator.valueLists Y G (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_258.{ec_u} C F M inst (ec31920_3696_1_259.{ec_u} C F ec_h0) (ec31920_3696_1_260.{ec_u} C F ec_h0 M (ec31920_3696_1_261.{ec_u} C F ec_h0 ec_h1 M inst_1))) y) → @OAI.NumberTheory.EffectiveVojta.HeightReading.Test.{ec_u} C M F ec_h0 ec_h1 (ec31920_3696_1_49.{ec_u} C M r) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{ec_u} C M inst F ec_h0 ec_h1 inst_1 Y y (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G) h) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ (∀ (x y : OAI.NumberTheory.EffectiveVojta.Recipe), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec31920_3696_1_50.{ec_u} C)) (ec31920_3696_1_52.{ec_u} C M (ec31920_3696_1_9 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec31920_3696_1_46.{ec_u} C) (ec31920_3696_1_46.{ec_u} C) (ec31920_3696_1_262.{ec_u} C M x) (ec31920_3696_1_262.{ec_u} C M y))) → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1] {K : Type} [inst_2 : Field.{0} K] [inst_3 : @Algebra.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_273.{ec_u} C F M (ec31920_3696_1_265.{ec_u} C F M inst (ec31920_3696_1_263.{ec_u} C F ec_h0) (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))))] {Y X : AlgebraicGeometry.Scheme.{0}} {π : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2))} {L : AlgebraicGeometry.Scheme.Modules.{0} X} {f : @Quiver.Hom.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.CategoryStruct.toQuiver.{0, 1} AlgebraicGeometry.Scheme.{0} (@CategoryTheory.Category.toCategoryStruct.{0, 1} AlgebraicGeometry.Scheme.{0} AlgebraicGeometry.Scheme.instCategory.{0})) Y X} [@AlgebraicGeometry.IsProper.{0} Y X f] {a : @OAI.NumberTheory.EffectiveVojta.Patch X K (@Field.toCommRing.{0} K inst_2) π} {α : K} {d : OAI.NumberTheory.EffectiveVojta.HeightCode} {P : @OAI.NumberTheory.EffectiveVojta.Presentation Y (@OAI.NumberTheory.Vojta.pb X Y f L)}, @OAI.NumberTheory.EffectiveVojta.Presentation.Realizes X Y K inst_2 π (@OAI.NumberTheory.Vojta.pb X Y f L) P f a α d → ∀ (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))), @Eq.{1} (@AlgebraicGeometry.Scheme.pt.{0} (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} X (@AlgebraicGeometry.Sp.{0} K (@Field.toCommRing.{0} K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) π (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y)) (@AlgebraicGeometry.Sp.pt.{0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toCommRing.{0} K inst_2) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_273.{ec_u} C F M (ec31920_3696_1_265.{ec_u} C F M inst (ec31920_3696_1_263.{ec_u} C F ec_h0) (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))))) inst_3)) → @Membership.mem.{0, 0} (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (AlgebraicGeometry.Scheme.Opens.{0} X) (@SetLike.instMembership.{0, 0} (AlgebraicGeometry.Scheme.Opens.{0} X) (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@TopologicalSpace.Opens.instSetLike.{0} (TopCat.carrier.{0} (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (ec31920_3696_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X K (@Field.toCommRing.{0} K inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support.{0} X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_274.{ec_u} C F M (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_276.{ec_u} C F ec_h0 M (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_268.{ec_u} C F M (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_269.{ec_u} C F M (ec31920_3696_1_270.{ec_u} C F M (ec31920_3696_1_267.{ec_u} C F M inst ec_h0 (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_271.{ec_u} C F M (ec31920_3696_1_267.{ec_u} C F M inst ec_h0 (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y)) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightReading.{ec_u} C M F ec_h0 ec_h1 (ec31920_3696_1_51.{ec_u} C M d) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_273.{ec_u} C F M (ec31920_3696_1_265.{ec_u} C F M inst (ec31920_3696_1_263.{ec_u} C F ec_h0) (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))))))) K (fun (x : K) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@RingHom.instFunLike.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toNonAssocSemiring.{0} K (@CommSemiring.toSemiring.{0} K (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)))) (@Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_273.{ec_u} C F M (ec31920_3696_1_265.{ec_u} C F M inst (ec31920_3696_1_263.{ec_u} C F ec_h0) (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))))))) (@Algebra.algebraMap.{0, 0} K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} K (@Field.toSemifield.{0} K inst_2)) (ec31920_3696_1_273.{ec_u} C F M (ec31920_3696_1_265.{ec_u} C F M inst (ec31920_3696_1_263.{ec_u} C F ec_h0) (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))))) inst_3) α) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F (@OAI.NumberTheory.EffectiveVojta.Patch.coord X K (@Field.toCommRing.{0} K inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_274.{ec_u} C F M (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_276.{ec_u} C F ec_h0 M (ec31920_3696_1_277.{ec_u} C F ec_h0 M (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_268.{ec_u} C F M (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_269.{ec_u} C F M (ec31920_3696_1_270.{ec_u} C F M (ec31920_3696_1_267.{ec_u} C F M inst ec_h0 (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_271.{ec_u} C F M (ec31920_3696_1_267.{ec_u} C F M inst ec_h0 (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y))) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price.{ec_u} C M inst F ec_h0 ec_h1 inst_1 X (@AlgebraicGeometry.Scheme.Hom.pt.{0} Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_3696_1_264.{ec_u} C F M inst (ec31920_3696_1_266.{ec_u} C F ec_h0) (ec31920_3696_1_272.{ec_u} C F ec_h0 M (ec31920_3696_1_275.{ec_u} C F ec_h0 ec_h1 M inst_1))) f y) L h) (@OAI.NumberTheory.EffectiveVojta.HeightReading.test_price.{ec_u} C F ec_h0 ec_h1) (ec31920_3696_1_257.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_279.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Recipe → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Recipe ec31920_3696_1_43 ec31920_3696_1_37) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_3696_1_49.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_280.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F inst → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_281.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M F inst → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_282.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → (inst : (c : C) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M F inst → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_283.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_3696_1_21.{ec_u} C F ec_h0

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_284.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_3696_1_17.{ec_u} C F ec_h0

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_285.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @ValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst) (@instIsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ValuationRing.of_field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_286.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_287.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : Semifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @IsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @instIsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_288.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {inst : CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)} {inst_1 : @IsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst))}, @ValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst inst_1 → @PreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ValuationRing.toPreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_289.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M F fun (c : C) ↦ @Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_3696_1_290.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_291.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), Nontrivial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @PreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)))) → @IsLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) inst)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ValuationRing.isLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_292.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_293.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M F (ec31920_3696_1_283.{ec_u} C F ec_h0) → Nontrivial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws.{ec_u} C M F (ec31920_3696_1_283.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_3696_1_294.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M F (ec31920_3696_1_284.{ec_u} C F ec_h0) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M F fun (c : C) ↦ @CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec31920_3696_1_284.{ec_u} C F ec_h0 c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.toSemiringLaws.{ec_u} C M F (ec31920_3696_1_284.{ec_u} C F ec_h0)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2000 in
/-- The price certificate for a reading from source patch coordinates, given
a geometric realization and a lift. -/
def shadow : Event fun M : ManySortedModel C =>
    ∀ [M.Basic] [M.NumberFieldTheory F] {K : Type} [Field K] [Algebra K (M.ty F)]
      {Y X : Scheme.{0}} {π : X ⟶ Sp K} {L : X.Modules} {f : Y ⟶ X} [IsProper f]
      {a : Patch π} {α : K} {d : HeightCode} {P : Presentation (OAI.NumberTheory.Vojta.pb f L)},
      P.Realizes f a α d →
      ∀ (y : Y.pt (M.ty F)), π.pt (f.pt y) = Sp.pt (algebraMap K (M.ty F)) →
      (f.pt y).support ∈ a.U → ∀ {h : M.R},
      M.heightReading (M.quote d) (algebraMap K (M.ty F) α) (M.list (a.coord (f.pt y))) h →
      Price (f.pt y) L h := by
  exact (by rename_i ec_h0 ec_h1; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ (x y : OAI.NumberTheory.EffectiveVojta.Recipe), @Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (ec31920_3696_1_50 C)) (ec31920_3696_1_52 C M (ec31920_3696_1_9 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair C M (ec31920_3696_1_46 C) (ec31920_3696_1_46 C) (ec31920_3696_1_279 C M x) (ec31920_3696_1_279 C M y))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory C M F ec_h0 ec_h1] {K : Type} [inst_2 : Field K] [inst_3 : @Algebra K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring K (@Field.toSemifield K inst_2)) (ec31920_3696_1_290 C F M (ec31920_3696_1_281 C F M inst (ec31920_3696_1_283 C F ec_h0) (ec31920_3696_1_294 C F ec_h0 M (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1)))))] {Y X : AlgebraicGeometry.Scheme} {π : @Quiver.Hom AlgebraicGeometry.Scheme (@CategoryTheory.CategoryStruct.toQuiver AlgebraicGeometry.Scheme (@CategoryTheory.Category.toCategoryStruct AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.instCategory)) X (@AlgebraicGeometry.Sp K (@Field.toCommRing K inst_2))} {L : AlgebraicGeometry.Scheme.Modules X} {f : @Quiver.Hom AlgebraicGeometry.Scheme (@CategoryTheory.CategoryStruct.toQuiver AlgebraicGeometry.Scheme (@CategoryTheory.Category.toCategoryStruct AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.instCategory)) Y X} [@AlgebraicGeometry.IsProper Y X f] {a : @OAI.NumberTheory.EffectiveVojta.Patch X K (@Field.toCommRing K inst_2) π} {α : K} {d : OAI.NumberTheory.EffectiveVojta.HeightCode} {P : @OAI.NumberTheory.EffectiveVojta.Presentation Y (@OAI.NumberTheory.Vojta.pb X Y f L)}, @OAI.NumberTheory.EffectiveVojta.Presentation.Realizes X Y K inst_2 π (@OAI.NumberTheory.Vojta.pb X Y f L) P f a α d → ∀ (y : @AlgebraicGeometry.Scheme.pt Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1)))), @Eq (@AlgebraicGeometry.Scheme.pt (@AlgebraicGeometry.Sp K (@Field.toCommRing K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1)))) (@AlgebraicGeometry.Scheme.Hom.pt X (@AlgebraicGeometry.Sp K (@Field.toCommRing K inst_2)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))) π (@AlgebraicGeometry.Scheme.Hom.pt Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))) f y)) (@AlgebraicGeometry.Sp.pt K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Field.toCommRing K inst_2) (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))) (@Algebra.algebraMap K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring K (@Field.toSemifield K inst_2)) (ec31920_3696_1_290 C F M (ec31920_3696_1_281 C F M inst (ec31920_3696_1_283 C F ec_h0) (ec31920_3696_1_294 C F ec_h0 M (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))))) inst_3)) → @Membership.mem (TopCat.carrier (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace (AlgebraicGeometry.Scheme.toLocallyRingedSpace X))))) (AlgebraicGeometry.Scheme.Opens X) (@SetLike.instMembership (AlgebraicGeometry.Scheme.Opens X) (TopCat.carrier (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace (AlgebraicGeometry.Scheme.toLocallyRingedSpace X))))) (@TopologicalSpace.Opens.instSetLike (TopCat.carrier (ec31920_3696_1_0 (ec31920_3696_1_8 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace (AlgebraicGeometry.Scheme.toLocallyRingedSpace X))))) (ec31920_3696_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace (AlgebraicGeometry.Scheme.toLocallyRingedSpace X))))) (@OAI.NumberTheory.EffectiveVojta.Patch.U X K (@Field.toCommRing K inst_2) π a) (@AlgebraicGeometry.Scheme.pt.support X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_291 C F M (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_293 C F ec_h0 M (ec31920_3696_1_294 C F ec_h0 M (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_288 C F M (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_287 C F M (ec31920_3696_1_286 C F M (ec31920_3696_1_280 C F M inst ec_h0 (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_285 C F M (ec31920_3696_1_280 C F M inst ec_h0 (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))) f y)) → ∀ {h : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R C M}, @OAI.NumberTheory.EffectiveVojta.ManySortedModel.heightReading C M F ec_h0 ec_h1 (ec31920_3696_1_51 C M d) (@DFunLike.coe (@RingHom K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semiring.toNonAssocSemiring K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst_2)))) (@Semiring.toNonAssocSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (ec31920_3696_1_290 C F M (ec31920_3696_1_281 C F M inst (ec31920_3696_1_283 C F ec_h0) (ec31920_3696_1_294 C F ec_h0 M (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))))))) K (fun (x : K) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@RingHom.instFunLike K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semiring.toNonAssocSemiring K (@CommSemiring.toSemiring K (@Semifield.toCommSemiring K (@Field.toSemifield K inst_2)))) (@Semiring.toNonAssocSemiring (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (ec31920_3696_1_290 C F M (ec31920_3696_1_281 C F M inst (ec31920_3696_1_283 C F ec_h0) (ec31920_3696_1_294 C F ec_h0 M (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))))))) (@Algebra.algebraMap K (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@Semifield.toCommSemiring K (@Field.toSemifield K inst_2)) (ec31920_3696_1_290 C F M (ec31920_3696_1_281 C F M inst (ec31920_3696_1_283 C F ec_h0) (ec31920_3696_1_294 C F ec_h0 M (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))))) inst_3) α) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list C M F (@OAI.NumberTheory.EffectiveVojta.Patch.coord X K (@Field.toCommRing K inst_2) π a (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_291 C F M (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_293 C F ec_h0 M (ec31920_3696_1_294 C F ec_h0 M (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1)))) (@ec31920_3696_1_288 C F M (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))) (ec31920_3696_1_287 C F M (ec31920_3696_1_286 C F M (ec31920_3696_1_280 C F M inst ec_h0 (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1)))) (ec31920_3696_1_285 C F M (ec31920_3696_1_280 C F M inst ec_h0 (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))))) (@AlgebraicGeometry.Scheme.Hom.pt Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))) f y))) h → @OAI.NumberTheory.EffectiveVojta.Geometry.Price C M inst F ec_h0 ec_h1 inst_1 X (@AlgebraicGeometry.Scheme.Hom.pt Y X (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (ec31920_3696_1_282 C F M inst (ec31920_3696_1_284 C F ec_h0) (ec31920_3696_1_289 C F ec_h0 M (ec31920_3696_1_292 C F ec_h0 ec_h1 M inst_1))) f y) L h) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote_prod C OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe ec31920_3696_1_40 ec31920_3696_1_40 ec31920_3696_1_43 ec31920_3696_1_43 ec31920_3696_1_37 ec31920_3696_1_37 (ec31920_3696_1_53 C) (ec31920_3696_1_53 C)) (ec31920_3696_1_278 C F ec_h0 ec_h1)))

end OAI.NumberTheory.EffectiveVojta.HeightReading
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

include g

/-! ## Target -/

omit g in
@[reducible] noncomputable def ec27162_8072_1_5404 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_5109 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5432 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B T : Real) ↦ ec27162_8072_1_5126 B T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5446 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_5045 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5477 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H K : Real) ↦ ec27162_8072_1_5116 H K

omit g in
@[reducible] noncomputable def ec27162_8072_1_5498 :
    Real → Real → Real → Int → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B K : Real) (θ : Int) ↦ ec27162_8072_1_5232 H B K θ

omit g in
@[reducible] noncomputable def ec27162_8072_1_5579 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5290 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5584 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1423) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5279 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5596 :
    (A D κ H c : Real) → Real → Real → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 170393600068157400646144396) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 170393600068157400646144396) ec27162_8072_1_1330) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5293 A D κ H c B K S T

omit g in
@[reducible] noncomputable def ec27162_8072_1_5625 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_5354 H B

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


