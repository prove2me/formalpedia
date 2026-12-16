-- Prove2me | Definitions.hex_84.hex_05.Def_OAIQ844VE344
-- name    : OAIQ844VE344
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:29:31.934486+00:00
-- url     : https://prove2.me/theorems/840547be-68f9-5b13-9946-ca07316b449f
-- title:
--   Definitions bundle OAIQ844VE344 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 271 declarations of OpenAI's Lean: 256 definitions and 15 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.Adjust`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_1`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_10`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_11`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_12`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_13`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_14`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_3`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_4`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_5`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_6`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_7`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_8`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.ec99355_2977_1_9`, `OAI.NumberTheory.EffectiveVojta.ContactReading.Internal.times`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_1`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_10`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_100`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_101`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_102`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_103`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_104`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_105`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_106`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_107`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_108`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_109`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_11`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_110`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_111`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_112`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_113`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_114`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_115`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_116`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_117`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_118`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_119`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_12`, `OAI.NumberTheory.EffectiveVojta.HeightReading.ec31920_1790_1_120` and 216 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_ContactReading_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ContactReading/Transfer.lean), [`EffectiveVojta_FinitePresentations`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/FinitePresentations.lean), [`EffectiveVojta_HeightReading_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HeightReading/Transfer.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundle `OAIQ844VE331` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE356`, `OAIQ844VE357` and `OAIQ844VE358`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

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
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Variables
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
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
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
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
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
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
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
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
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
import Definitions.hex_bc.hex_10.Def_OAIQ844VE331

section
-- module Solutions.OAIQ844VE.EffectiveVojta_FinitePresentations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpreting finite presentations

Evaluation of a quoted polynomial agrees with evaluation in the interpreted field.
For recipes, the fixed arities force the internal lists of witnesses and outputs
to have standard length. These compatibility results are uniform in the codes.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta

open ManySortedModel
universe u

variable {C : Type u} (F : Fam C) [∀ c, Field (F c)]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in -- ValidCode instance tree
def Recipe.shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (r : Recipe) (β : M.ty F)
          (xs : List (M.ty F)) (Z : M.ty F.list),
        M.evalRecipe (M.quote r) β (M.list xs) Z ↔
        ∃ zs ∈ r.eval β xs, Z = M.list zs := by
  exact (by rename_i ec_h0; exact (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws C M F ec_h0] (d : OAI.NumberTheory.EffectiveVojta.Clause) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (Z : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (ec46982_7635_1_3 C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalClause C F ec_h0 M (ec46982_7635_1_66 C M d) β (ec46982_7635_1_92 C F M xs) Z) (@Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (zs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Membership.mem (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (Set (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F))) (@Set.instMembership (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F))) (@OAI.NumberTheory.EffectiveVojta.Clause.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 inst_1) d β xs) zs) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (ec46982_7635_1_3 C F)) Z (ec46982_7635_1_92 C F M zs)))) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws C M F ec_h0] (r : OAI.NumberTheory.EffectiveVojta.Recipe) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (xs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (Z : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (ec46982_7635_1_3 C F)), Iff (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalRecipe C M F ec_h0 (ec46982_7635_1_67 C M r) β (ec46982_7635_1_93 C F M xs) Z) (@Exists (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) fun (zs : List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) ↦ And (@Membership.mem (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F)) (Set (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F))) (@Set.instMembership (List (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F))) (@OAI.NumberTheory.EffectiveVojta.Recipe.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws C M F inst ec_h0 inst_1) r β xs) zs) (@Eq (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty C M (ec46982_7635_1_3 C F)) Z (ec46982_7635_1_93 C F M zs)))) (@OAI.NumberTheory.EffectiveVojta.Clause.shadow C F ec_h0) (ec46982_7635_1_171 C F ec_h0)))

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ContactReading_Transfer
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

-- Partial application of the multiplication symbol.
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def times (a : M.ty F) : M.ty (F ⟶ₛ F) :=
  M.fn (F ⟶ₛ F ⟶ₛ F) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 1000118000798001467) (instOfNatNat (nat_lit 1000118000798001467))))) (fun c (x y : F c) => x * y) a

def Adjust (proj : M.ty (.quote Bool)) (ys zs : M.ty F.list) : Prop :=
  (proj = M.boolTrue → ∃ a : M.ty F, a ≠ 0 ∧ zs = M.lmap (times a) ys ∧ M.lmem 1 zs) ∧
  (proj ≠ M.boolTrue → zs = ys)

variable (v : M.Place F)

variable (F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_2977_1_0 :
    ∀ {β : Type}, Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Nonempty.{1} β → Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @instNonemptyProd.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_1 :
    {β : Type} → OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Named β → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec99355_2977_1_2 :
    Nonempty.{1} Nat :=
  @instNonemptyOfInhabited.{1} Nat instInhabitedNat

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_3.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.cons.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_4.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_5.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.nil.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_6.{ec_u} :
    (C : Type ec_u) → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Coeff → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Coeff → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Coeff

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_7.{ec_u} :
    (C : Type ec_u) → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_8.{ec_u} :
    (C : Type ec_u) → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Recipe

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_9.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_10 :
    Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly :=
  @Prod.snd.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_11.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec99355_2977_1_3.{ec_u} C F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_12 :
    Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Recipe :=
  @Prod.fst.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_13.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec99355_2977_1_4.{ec_u} C F F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec99355_2977_1_14 :
    OAI.NumberTheory.EffectiveVojta.Recipe → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @Prod.mk.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

end Internal

end OAI.NumberTheory.EffectiveVojta.ContactReading
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HeightReading_Transfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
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
theorem ec31920_1790_1_0 :
    Nonempty.{1} Nat :=
  @instNonemptyOfInhabited.{1} Nat instInhabitedNat

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_1 :
    {β : Type} → OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Named β → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_2.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_1790_1_3 :
    ∀ {β : Type}, Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Nonempty.{1} β → Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @instNonemptyProd.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_4.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_5.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.nil.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_6.{ec_u} :
    (C : Type ec_u) → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Recipe → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Recipe

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_7.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.cons.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_8.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_7.{ec_u} C F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_9.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_10.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.cost.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_11.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.place.{ec_u} C F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_12.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec31920_1790_1_7.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_13.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec31920_1790_1_2.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_14.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec31920_1790_1_9.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_15.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec31920_1790_1_9.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_16.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_7.{ec_u} C (ec31920_1790_1_2.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_17.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_18.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_13.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_19.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec31920_1790_1_11.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_20.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_13.{ec_u} C F (ec31920_1790_1_14.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_21.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_13.{ec_u} C F (ec31920_1790_1_18.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_22.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_4.{ec_u} C F (ec31920_1790_1_20.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_23.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_4.{ec_u} C F (ec31920_1790_1_21.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_24 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_1790_1_25 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} ec31920_1790_1_0) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) ec31920_1790_1_0))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_26 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Clause (@OAI.NumberTheory.EffectiveVojta.instNamedProd Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedNat (@ec31920_1790_1_1 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec31920_1790_1_24 (@ec31920_1790_1_1 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec31920_1790_1_24 ec31920_1790_1_24)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_27.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec31920_1790_1_6.{ec_u} C (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) from inferInstance) ec31920_1790_1_26

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_28.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.HeightCode (show Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe) from inferInstance) (@OAI.NumberTheory.EffectiveVojta.instNamedProd OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe ec31920_1790_1_26 ec31920_1790_1_26)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_29.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec31920_1790_1_6.{ec_u} C (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Clause List.instMonad.{0} (@instNonemptyProd.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec31920_1790_1_0 (@ec31920_1790_1_3 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec31920_1790_1_25 (@ec31920_1790_1_3 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec31920_1790_1_25 ec31920_1790_1_25)))) ec31920_1790_1_26

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_30.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec31920_1790_1_29.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_31.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec31920_1790_1_7.{ec_u} C (ec31920_1790_1_29.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_32.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec31920_1790_1_31.{ec_u} C (ec31920_1790_1_5.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_33.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec31920_1790_1_29.{ec_u} C) (ec31920_1790_1_29.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_34.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec31920_1790_1_31.{ec_u} C (ec31920_1790_1_32.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_35.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_8.{ec_u} C F (ec31920_1790_1_34.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_36.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_35.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec31920_1790_1_35.{ec_u} C F)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec31920_1790_1_35.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_37.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_16.{ec_u} C F (ec31920_1790_1_35.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_38.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_37.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec31920_1790_1_37.{ec_u} C F)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec31920_1790_1_37.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_39.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_37.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec31920_1790_1_37.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_40.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_12.{ec_u} C (ec31920_1790_1_37.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_41.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec31920_1790_1_40.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_42.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec31920_1790_1_40.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_43.{ec_u} :
    (C : Type ec_u) → (F A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec31920_1790_1_40.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_44.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec31920_1790_1_40.{ec_u} C F)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec31920_1790_1_40.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_45.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_12.{ec_u} C (ec31920_1790_1_40.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_46.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_45.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec31920_1790_1_45.{ec_u} C F)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec31920_1790_1_45.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_47.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_45.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec31920_1790_1_45.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_48.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_12.{ec_u} C (ec31920_1790_1_45.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_49.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_45.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_45.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_46.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_50.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec31920_1790_1_48.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_51.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec31920_1790_1_48.{ec_u} C F)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec31920_1790_1_48.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_52.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_53.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_54.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec31920_1790_1_2.{ec_u} C F) (ec31920_1790_1_48.{ec_u} C F)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_55.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec31920_1790_1_2.{ec_u} C F) (ec31920_1790_1_48.{ec_u} C F)) (ec31920_1790_1_2.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_56.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_16.{ec_u} C F (ec31920_1790_1_48.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_57.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec31920_1790_1_2.{ec_u} C F) (ec31920_1790_1_48.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_51.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_2.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_58.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec31920_1790_1_56.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_59.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec31920_1790_1_56.{ec_u} C F)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec31920_1790_1_56.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_60.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec31920_1790_1_56.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_61.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec31920_1790_1_56.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_62.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec31920_1790_1_56.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_63.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec31920_1790_1_2.{ec_u} C F) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_60.{ec_u} C F (ec31920_1790_1_2.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_64.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_58.{ec_u} C F (ec31920_1790_1_2.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_65.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_56.{ec_u} C F)) (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_66.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_56.{ec_u} C F)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_67.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec31920_1790_1_2.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_63.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_68.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_7.{ec_u} C (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_56.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_69.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_56.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_59.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_70.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_71.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_72.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_73.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_70.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_74.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec31920_1790_1_2.{ec_u} C F) (ec31920_1790_1_18.{ec_u} C F)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_18.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_63.{ec_u} C F (ec31920_1790_1_18.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_75.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_76.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F (ec31920_1790_1_21.{ec_u} C F)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_21.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_60.{ec_u} C F F (ec31920_1790_1_21.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_77.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_7.{ec_u} C (ec31920_1790_1_11.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_78.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_77.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec31920_1790_1_77.{ec_u} C F ec_h0 ec_h1)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec31920_1790_1_77.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_79.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_8.{ec_u} C F (ec31920_1790_1_77.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_80.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_81.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_82.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_83.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_84.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_85.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_86.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_87.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_82.{ec_u} C F ec_h0 ec_h1 F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_88.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_82.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_89.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec31920_1790_1_11.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_11.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_82.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_11.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_90.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec31920_1790_1_30.{ec_u} C (ec31920_1790_1_33.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_91.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_34.{ec_u} C) (ec31920_1790_1_29.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) F (ec31920_1790_1_34.{ec_u} C)) (ec31920_1790_1_29.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec31920_1790_1_34.{ec_u} C) (ec31920_1790_1_29.{ec_u} C) F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_92.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_35.{ec_u} C F) (ec31920_1790_1_29.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec31920_1790_1_2.{ec_u} C F) (ec31920_1790_1_35.{ec_u} C F)) (ec31920_1790_1_29.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_36.{ec_u} C F (ec31920_1790_1_29.{ec_u} C) (ec31920_1790_1_2.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_93.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_37.{ec_u} C F) (ec31920_1790_1_29.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_37.{ec_u} C F)) (ec31920_1790_1_29.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_38.{ec_u} C F (ec31920_1790_1_29.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_94.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec31920_1790_1_29.{ec_u} C) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (ec31920_1790_1_29.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_41.{ec_u} C F (ec31920_1790_1_29.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_95.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (ec31920_1790_1_29.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (ec31920_1790_1_29.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_42.{ec_u} C F (ec31920_1790_1_29.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_96.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (ec31920_1790_1_29.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_40.{ec_u} C F)) (ec31920_1790_1_29.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_44.{ec_u} C F (ec31920_1790_1_29.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_97.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_45.{ec_u} C F) (ec31920_1790_1_29.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_45.{ec_u} C F)) (ec31920_1790_1_29.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_46.{ec_u} C F (ec31920_1790_1_29.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_98.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) (ec31920_1790_1_29.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec31920_1790_1_2.{ec_u} C F) (ec31920_1790_1_48.{ec_u} C F)) (ec31920_1790_1_29.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_51.{ec_u} C F (ec31920_1790_1_29.{ec_u} C) (ec31920_1790_1_2.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_99.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_29.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_29.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_58.{ec_u} C F (ec31920_1790_1_29.{ec_u} C)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_100.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_37.{ec_u} C F)) (ec31920_1790_1_2.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_38.{ec_u} C F (ec31920_1790_1_2.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec31920_1790_1_35.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_101.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_45.{ec_u} C F)) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_49.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_102.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_64.{ec_u} C F (ec31920_1790_1_55.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_103.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_86.{ec_u} C F ec_h0 ec_h1 F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec31920_1790_1_77.{ec_u} C F ec_h0 ec_h1) F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_104.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_19.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_82.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_19.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_84.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_17.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_19.{ec_u} C F ec_h0 ec_h1)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775217832608434845261154) (instOfNatNat (nat_lit 161775217832608434845261154)))) fun (c : C) (f : @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c) (ec_h1 c)) (v : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec31920_1790_1_11.{ec_u} C F ec_h0 ec_h1) c) ↦ @DFunLike.coe.{1, 1, 1} (@OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.Cost (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c) (ec_h1 c)) (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (fun (x : @OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ Real) (@Finsupp.instFunLike.{0, 0} (@OAI.NumberTheory.Transcendence.Arith.Place.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) Real Real.instZero) f v)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_105.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_27.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_23.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @ec31920_1790_1_60.{ec_u} C F (ec31920_1790_1_27.{ec_u} C) (ec31920_1790_1_23.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec31920_1790_1_27.{ec_u} C) (ec31920_1790_1_23.{ec_u} C F)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 190174129935955532134383779) (instOfNatNat (nat_lit 190174129935955532134383779)))) fun (x : C) (r : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec31920_1790_1_27.{ec_u} C) x) (β : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (xs ys : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec31920_1790_1_2.{ec_u} C F) x) ↦ @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec31920_1790_1_2.{ec_u} C F) x) (Set.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x))) (@Set.instMembership.{0} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x))) (@OAI.NumberTheory.EffectiveVojta.Recipe.eval (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (ec_h0 x) r β xs) ys)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_106.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_37.{ec_u} C F)) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_38.{ec_u} C F F (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec31920_1790_1_36.{ec_u} C F F (ec31920_1790_1_2.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec31920_1790_1_34.{ec_u} C) F))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_107.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_11.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_86.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_11.{ec_u} C F ec_h0 ec_h1) (@ec31920_1790_1_78.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_11.{ec_u} C F ec_h0 ec_h1) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_11.{ec_u} C F ec_h0 ec_h1)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_108.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_17.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 161775225832663434959261219) (instOfNatNat (nat_lit 161775225832663434959261219)))) fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.mean (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (ec_h0 x) (ec_h1 x)) (@ec31920_1790_1_70.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_65.{ec_u} C F ec_h0 ec_h1))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_109.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_37.{ec_u} C F)) (ec31920_1790_1_29.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_93.{ec_u} C F (ec31920_1790_1_92.{ec_u} C F (ec31920_1790_1_91.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec31920_1790_1_32.{ec_u} C) (ec31920_1790_1_29.{ec_u} C))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_110.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_64.{ec_u} C F (@ec31920_1790_1_51.{ec_u} C F (ec31920_1790_1_2.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) (@ec31920_1790_1_46.{ec_u} C F (ec31920_1790_1_2.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec31920_1790_1_44.{ec_u} C F (ec31920_1790_1_2.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_100.{ec_u} C F))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_111.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_37.{ec_u} C F)) (ec31920_1790_1_29.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec31920_1790_1_93.{ec_u} C F (ec31920_1790_1_92.{ec_u} C F (ec31920_1790_1_91.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec31920_1790_1_32.{ec_u} C) (ec31920_1790_1_29.{ec_u} C) (ec31920_1790_1_29.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec31920_1790_1_5.{ec_u} C) (ec31920_1790_1_29.{ec_u} C)))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_112.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_83.{ec_u} C F ec_h0 ec_h1 (@ec31920_1790_1_81.{ec_u} C F ec_h0 ec_h1 F (ec31920_1790_1_103.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_84.{ec_u} C F ec_h0 ec_h1 F (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))) fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c))))))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.false.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_113.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_58.{ec_u} C F F (@ec31920_1790_1_51.{ec_u} C F F (ec31920_1790_1_2.{ec_u} C F) (@ec31920_1790_1_46.{ec_u} C F F (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec31920_1790_1_44.{ec_u} C F F (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_106.{ec_u} C F))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_114.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_89.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_104.{ec_u} C F ec_h0 ec_h1 (@ec31920_1790_1_86.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) (@ec31920_1790_1_78.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) F (@ec31920_1790_1_72.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_11.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_65.{ec_u} C F ec_h0 ec_h1))))) (ec31920_1790_1_107.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_115.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_89.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_104.{ec_u} C F ec_h0 ec_h1 (@ec31920_1790_1_87.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_84.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_4.{ec_u} C F (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 262258640031860251577660148) (instOfNatNat (nat_lit 262258640031860251577660148)))) fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld.logAbs (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (ec_h0 x) (ec_h1 x)) (ec31920_1790_1_103.{ec_u} C F ec_h0 ec_h1))) (ec31920_1790_1_107.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_116.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_80.{ec_u} C F ec_h0 ec_h1 (@ec31920_1790_1_82.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_2.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec31920_1790_1_87.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_18.{ec_u} C F) (ec31920_1790_1_84.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_4.{ec_u} C F (ec31920_1790_1_18.{ec_u} C F)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 549505719688879257985871079) (instOfNatNat (nat_lit 549505719688879257985871079)))) fun (c : C) (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) xs x) (ec31920_1790_1_103.{ec_u} C F ec_h0 ec_h1)) (@ec31920_1790_1_86.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_2.{ec_u} C F) (@ec31920_1790_1_78.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_2.{ec_u} C F) F (@ec31920_1790_1_72.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_2.{ec_u} C F) (ec31920_1790_1_11.{ec_u} C F ec_h0 ec_h1) (@ec31920_1790_1_59.{ec_u} C F (ec31920_1790_1_2.{ec_u} C F) (ec31920_1790_1_10.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_55.{ec_u} C F))))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_117.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_21.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_76.{ec_u} C F (ec31920_1790_1_105.{ec_u} C F ec_h0 (ec31920_1790_1_99.{ec_u} C F (ec31920_1790_1_98.{ec_u} C F (ec31920_1790_1_97.{ec_u} C F (ec31920_1790_1_96.{ec_u} C F (ec31920_1790_1_109.{ec_u} C F)))))) (ec31920_1790_1_113.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_118.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_81.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_115.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_114.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_119.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_21.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_76.{ec_u} C F (ec31920_1790_1_105.{ec_u} C F ec_h0 (ec31920_1790_1_99.{ec_u} C F (ec31920_1790_1_98.{ec_u} C F (ec31920_1790_1_97.{ec_u} C F (ec31920_1790_1_96.{ec_u} C F (ec31920_1790_1_111.{ec_u} C F)))))) (ec31920_1790_1_113.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_120.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_18.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_74.{ec_u} C F (ec31920_1790_1_117.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_121.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (ec31920_1790_1_33.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec31920_1790_1_94.{ec_u} C F (ec31920_1790_1_33.{ec_u} C) (@ec31920_1790_1_94.{ec_u} C F (ec31920_1790_1_90.{ec_u} C) (ec31920_1790_1_43.{ec_u} C F (ec31920_1790_1_30.{ec_u} C (ec31920_1790_1_90.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 386767332011054140219595653) (instOfNatNat (nat_lit 386767332011054140219595653)))) fun (x : C) ↦ @Prod.mk.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec31920_1790_1_29.{ec_u} C) x) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec31920_1790_1_29.{ec_u} C) x)) (ec31920_1790_1_95.{ec_u} C F (ec31920_1790_1_111.{ec_u} C F))) (ec31920_1790_1_95.{ec_u} C F (ec31920_1790_1_109.{ec_u} C F))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_122.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_18.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_74.{ec_u} C F (ec31920_1790_1_119.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_123.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_88.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec31920_1790_1_88.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_14.{ec_u} C) (ec31920_1790_1_84.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_9.{ec_u} C (ec31920_1790_1_14.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000114000434) (instOfNatNat (nat_lit 1000114000434)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @LE.le.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instLE a b) (ec31920_1790_1_115.{ec_u} C F ec_h0 ec_h1)) (ec31920_1790_1_114.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_124.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_80.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_123.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_125.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (ec31920_1790_1_22.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_41.{ec_u} C F (ec31920_1790_1_28.{ec_u} C) (ec31920_1790_1_22.{ec_u} C F) (ec31920_1790_1_43.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec31920_1790_1_28.{ec_u} C) (ec31920_1790_1_22.{ec_u} C F)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 576895910129014398635930495) (instOfNatNat (nat_lit 576895910129014398635930495)))) fun (c : C) ↦ @OAI.NumberTheory.EffectiveVojta.HeightReading (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c) (ec_h1 c)) (ec31920_1790_1_121.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_126.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (ec31920_1790_1_20.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_41.{ec_u} C F F (ec31920_1790_1_20.{ec_u} C F) (ec31920_1790_1_125.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_127.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_18.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_120.{ec_u} C F ec_h0 (ec31920_1790_1_110.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_128.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_18.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_122.{ec_u} C F ec_h0 (ec31920_1790_1_110.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_129.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_67.{ec_u} C F (ec31920_1790_1_127.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_130.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_85.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_112.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_118.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_131.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_67.{ec_u} C F (ec31920_1790_1_128.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_132.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (ec31920_1790_1_20.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_126.{ec_u} C F ec_h0 ec_h1 (@ec31920_1790_1_42.{ec_u} C F F (ec31920_1790_1_106.{ec_u} C F))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_133.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_129.{ec_u} C F ec_h0 (ec31920_1790_1_102.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_134.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (ec31920_1790_1_14.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_41.{ec_u} C F (ec31920_1790_1_2.{ec_u} C F) (ec31920_1790_1_14.{ec_u} C) (ec31920_1790_1_132.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_135.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_131.{ec_u} C F ec_h0 (ec31920_1790_1_102.{ec_u} C F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_136.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_62.{ec_u} C F (ec31920_1790_1_133.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_137.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_83.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_112.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_124.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_138.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_62.{ec_u} C F (ec31920_1790_1_135.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_139.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_61.{ec_u} C F (ec31920_1790_1_136.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_140.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_1790_1_61.{ec_u} C F (ec31920_1790_1_138.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_141.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (ec31920_1790_1_14.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_134.{ec_u} C F ec_h0 ec_h1 (@ec31920_1790_1_42.{ec_u} C F (ec31920_1790_1_2.{ec_u} C F) (ec31920_1790_1_100.{ec_u} C F))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_142.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @ec31920_1790_1_41.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (ec31920_1790_1_141.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_143.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_142.{ec_u} C F ec_h0 ec_h1 (@ec31920_1790_1_42.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_39.{ec_u} C F))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_144.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (ec31920_1790_1_143.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_145.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (ec31920_1790_1_144.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_146.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_85.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_116.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_130.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_147.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_77.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec31920_1790_1_77.{ec_u} C F ec_h0 ec_h1) F (ec31920_1790_1_146.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_148.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_79.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_83.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_116.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_137.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_149.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_77.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec31920_1790_1_77.{ec_u} C F ec_h0 ec_h1) F (ec31920_1790_1_148.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_150.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_77.{ec_u} C F ec_h0 ec_h1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_77.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.and.{ec_u} C (ec31920_1790_1_77.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_149.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_151.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_77.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_150.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_147.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_152.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_11.{ec_u} C F ec_h0 ec_h1) (ec31920_1790_1_151.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_153.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_71.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_75.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_73.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_69.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_57.{ec_u} C F (ec31920_1790_1_47.{ec_u} C F)))) (ec31920_1790_1_108.{ec_u} C F ec_h0 ec_h1)) (ec31920_1790_1_152.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_154.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_68.{ec_u} C F ec_h0 ec_h1) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_71.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_75.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_73.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_69.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_57.{ec_u} C F (ec31920_1790_1_101.{ec_u} C F)))) (ec31920_1790_1_108.{ec_u} C F ec_h0 ec_h1)) (ec31920_1790_1_152.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_155.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_66.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_153.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_156.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_66.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_154.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_157.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_139.{ec_u} C F ec_h0 (ec31920_1790_1_155.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_158.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_54.{ec_u} C F (ec31920_1790_1_157.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_159.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_56.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_140.{ec_u} C F ec_h0 (ec31920_1790_1_156.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_160.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_50.{ec_u} C F (ec31920_1790_1_158.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_161.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_54.{ec_u} C F (ec31920_1790_1_159.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_162.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_50.{ec_u} C F (ec31920_1790_1_161.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_163.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_160.{ec_u} C F ec_h0 ec_h1 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_52.{ec_u} C F (ec31920_1790_1_49.{ec_u} C F (@ec31920_1790_1_44.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_39.{ec_u} C F)))) (@ec31920_1790_1_53.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (@ec31920_1790_1_53.{ec_u} C F (ec31920_1790_1_15.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) (ec31920_1790_1_9.{ec_u} C (ec31920_1790_1_15.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000124000834001511) (instOfNatNat (nat_lit 1000124000834001511)))) fun (c : C) (a b : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) ↦ @HSub.hSub.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) (@instHSub.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) c) Real.instSub) a b) (ec31920_1790_1_52.{ec_u} C F (ec31920_1790_1_101.{ec_u} C F))) (ec31920_1790_1_52.{ec_u} C F (ec31920_1790_1_47.{ec_u} C F))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_164.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_48.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_162.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_163.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_165.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_45.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec31920_1790_1_45.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_164.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_166.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.ex.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_165.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_167.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_40.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ ec31920_1790_1_145.{ec_u} C F ec_h0 ec_h1 (ec31920_1790_1_166.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_168.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_37.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec31920_1790_1_37.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) (ec31920_1790_1_167.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_169.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_35.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec31920_1790_1_35.{ec_u} C F) (ec31920_1790_1_2.{ec_u} C F) (ec31920_1790_1_168.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_170.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_34.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec31920_1790_1_34.{ec_u} C) F (ec31920_1790_1_169.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_171.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_32.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec31920_1790_1_32.{ec_u} C) (ec31920_1790_1_29.{ec_u} C) (ec31920_1790_1_170.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_172.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec31920_1790_1_5.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec31920_1790_1_5.{ec_u} C) (ec31920_1790_1_29.{ec_u} C) (ec31920_1790_1_171.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_1790_1_173.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (∀ (c : C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec31920_1790_1_172.{ec_u} C F ec_h0 ec_h1) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.std.{ec_u} C c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec31920_1790_1_172.{ec_u} C F ec_h0 ec_h1)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec31920_1790_1_172.{ec_u} C F ec_h0 ec_h1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_0 :
    {β : Type} → Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Primcodable.{0} β → Primcodable.{0} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @Primcodable.prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_1.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_2 :
    Primcodable.{0} Nat :=
  @Primcodable.ofDenumerable.{0} Nat Denumerable.nat

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_3 :
    Nonempty.{1} Nat :=
  @instNonemptyOfInhabited.{1} Nat instInhabitedNat

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_4 :
    {β : Type} → OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Named β → OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_5 :
    @AlgebraicGeometry.PresheafedSpace.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} → TopCat.{0} :=
  @AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0}

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_6 :
    @AlgebraicGeometry.SheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} → @AlgebraicGeometry.PresheafedSpace.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} :=
  @AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0}

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_7 :
    ∀ {β : Type}, Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → Nonempty.{1} β → Nonempty.{1} (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) β) :=
  @instNonemptyProd.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_8 :
    ∀ {a₁ a₂ : Prop} (f : Prop → Prop), @Eq.{1} Prop a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Prop Prop

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_9.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) ↦ @Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_10.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) ↦ @Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_11 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_12 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Poly (@Primcodable.list.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@Primcodable.prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@Primcodable.list.{0} Nat ec31920_2212_1_2) (@Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.RatCode (@Primcodable.prod.{0, 0} Int Nat (@Primcodable.ofDenumerable.{0} Int Denumerable.int) ec31920_2212_1_2))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_13.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → Zero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) ↦ @MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_14.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) ↦ @Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_15 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} ec31920_2212_1_3) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) ec31920_2212_1_3))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_16.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Recipe → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Recipe (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Clause List.instMonad.{0} (@instNonemptyProd.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec31920_2212_1_3 (@ec31920_2212_1_7 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec31920_2212_1_15 (@ec31920_2212_1_7 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec31920_2212_1_15 ec31920_2212_1_15)))) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Clause (@OAI.NumberTheory.EffectiveVojta.instNamedProd Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedNat (@ec31920_2212_1_4 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec31920_2212_1_11 (@ec31920_2212_1_4 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec31920_2212_1_11 ec31920_2212_1_11))))) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Recipe (@Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Clause (@Primcodable.prod.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec31920_2212_1_2 (@ec31920_2212_1_0 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec31920_2212_1_12 (@ec31920_2212_1_0 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec31920_2212_1_12 ec31920_2212_1_12)))) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Clause List.instMonad.{0} (@instNonemptyProd.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec31920_2212_1_3 (@ec31920_2212_1_7 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec31920_2212_1_15 (@ec31920_2212_1_7 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec31920_2212_1_15 ec31920_2212_1_15)))) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Clause (@OAI.NumberTheory.EffectiveVojta.instNamedProd Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedNat (@ec31920_2212_1_4 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec31920_2212_1_11 (@ec31920_2212_1_4 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec31920_2212_1_11 ec31920_2212_1_11))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_17 :
    (Y : AlgebraicGeometry.Scheme.{0}) → (G : OAI.NumberTheory.EffectiveVojta.Generator Y) → Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G) → AddCommGrpCat.carrier.{0} (@CategoryTheory.Functor.obj.{0, 0, 0, 1} (Opposite.{1} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))) (@CategoryTheory.Category.opposite.{0, 0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.smallCategory.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instPartialOrder.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))) Ab.{0} AddCommGrpCat.instCategory.{0} (@AlgebraicGeometry.Scheme.Modules.presheaf.{0} Y (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G)) (@Opposite.op.{1} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Top.top.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@OrderTop.toTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@BoundedOrder.toOrderTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@CompleteLattice.toBoundedOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))))))))) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @OAI.NumberTheory.EffectiveVojta.Generator.s Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_18 :
    (Y : AlgebraicGeometry.Scheme.{0}) → OAI.NumberTheory.EffectiveVojta.Generator Y → AlgebraicGeometry.Scheme.Modules.{0} Y :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @OAI.NumberTheory.EffectiveVojta.Generator.L Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_19 :
    (Y : AlgebraicGeometry.Scheme.{0}) → OAI.NumberTheory.EffectiveVojta.Generator Y → Nat :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @OAI.NumberTheory.EffectiveVojta.Generator.n Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_20.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_22.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_2212_1_10.{ec_u} C F ec_h0

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_23.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Recipe → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Recipe (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Clause List.instMonad.{0} (@instNonemptyProd.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ec31920_2212_1_3 (@ec31920_2212_1_7 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec31920_2212_1_15 (@ec31920_2212_1_7 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec31920_2212_1_15 ec31920_2212_1_15)))) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Clause (@OAI.NumberTheory.EffectiveVojta.instNamedProd Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) OAI.NumberTheory.EffectiveVojta.instNamedNat (@ec31920_2212_1_4 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ec31920_2212_1_11 (@ec31920_2212_1_4 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec31920_2212_1_11 ec31920_2212_1_11))))) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (r : OAI.NumberTheory.EffectiveVojta.Recipe) ↦ ec31920_2212_1_16.{ec_u} C M r

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_24.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec31920_2212_1_9.{ec_u} C F ec_h0

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_26 :
    AlgebraicGeometry.Scheme.{0} → TopCat.{0} :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) ↦ ec31920_2212_1_5 (ec31920_2212_1_6 (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_28.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec31920_2212_1_20.{ec_u} C F M xs

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_29.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → HMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @instHMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_30.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → CommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_31.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.eval.{ec_u} C M F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_32.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.logAbs.{ec_u} C M F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_33.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.mean.{ec_u} C M F ec_h0 ec_h1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_34 :
    (Y : AlgebraicGeometry.Scheme.{0}) → TopologicalSpace.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) ↦ TopCat.str.{0} (ec31920_2212_1_26 Y)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_35.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instLETyOfTy.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C) fun (c : C) ↦ Real.instLE

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_36.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_38.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Mul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instMulTyOfTy.{ec_u} C M F (ec31920_2212_1_14.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_39.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (Y : AlgebraicGeometry.Scheme.{0}) → (G : OAI.NumberTheory.EffectiveVojta.Generator Y) → (Fin (ec31920_2212_1_19 Y G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_40.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → Zero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy.{ec_u} C M F (ec31920_2212_1_13.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_41.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.{ec_u} C M F fun (c : C) ↦ @Field.toCommRing.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0 (ec31920_2212_1_36.{ec_u} C F ec_h0 ec_h1 M inst)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_42.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → HMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @HMul.hMul.{0, 0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_43.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 (ec31920_2212_1_36.{ec_u} C F ec_h0 ec_h1 M inst_1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_44 :
    (Y : AlgebraicGeometry.Scheme.{0}) → CompleteLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (ec31920_2212_1_34 Y)) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) ↦ @TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (ec31920_2212_1_34 Y)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_45.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_40.{ec_u} C F ec_h0 M))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_46.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.SemiringLaws.{ec_u} C M F fun (c : C) ↦ @CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec31920_2212_1_24.{ec_u} C F ec_h0 c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.RingLaws.toSemiringLaws.{ec_u} C M F (ec31920_2212_1_24.{ec_u} C F ec_h0) (ec31920_2212_1_41.{ec_u} C F ec_h0 ec_h1 M inst)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_47.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F inst (ec31920_2212_1_24.{ec_u} C F ec_h0) (ec31920_2212_1_41.{ec_u} C F ec_h0 ec_h1 M inst_1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_48.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1), @IsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_43.{ec_u} C F ec_h0 ec_h1 M inst inst_1)))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @instIsDomain.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_43.{ec_u} C F ec_h0 ec_h1 M inst inst_1))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_49.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_2212_1_42.{ec_u} C F M (ec31920_2212_1_29.{ec_u} C F M (ec31920_2212_1_38.{ec_u} C F ec_h0 M))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_50.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Nontrivial.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instNontrivialTyOfSemiringLaws.{ec_u} C M F (ec31920_2212_1_22.{ec_u} C F ec_h0) (ec31920_2212_1_46.{ec_u} C F ec_h0 ec_h1 M inst)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_51 :
    (Y : AlgebraicGeometry.Scheme.{0}) → NonAssocSemiring.{0} ((i : TopCat.carrier.{0} (ec31920_2212_1_26 Y)) → AlgebraicGeometry.Scheme.Os.{0} Y i) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) ↦ @Pi.nonAssocSemiring.{0, 0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (AlgebraicGeometry.Scheme.Os.{0} Y) fun (i : TopCat.carrier.{0} (ec31920_2212_1_26 Y)) ↦ @Semiring.toNonAssocSemiring.{0} (AlgebraicGeometry.Scheme.Os.{0} Y i) (@CommSemiring.toSemiring.{0} (AlgebraicGeometry.Scheme.Os.{0} Y i) (@CommRing.toCommSemiring.{0} (AlgebraicGeometry.Scheme.Os.{0} Y i) (AlgebraicGeometry.Scheme.instCommRingOs.{0} Y i)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_52.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_30.{ec_u} C F M (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_47.{ec_u} C F ec_h0 ec_h1 M inst inst_1))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_53.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_30.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringTyOfSemiringLaws.{ec_u} C M F inst (ec31920_2212_1_22.{ec_u} C F ec_h0) (ec31920_2212_1_46.{ec_u} C F ec_h0 ec_h1 M inst_1))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_54.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Monoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @Semiring.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_52.{ec_u} C F ec_h0 ec_h1 M inst inst_1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_55.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → NonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @Semiring.toNonAssocSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_52.{ec_u} C F ec_h0 ec_h1 M inst inst_1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_56.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) → @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @Units.val.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_57.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_42.{ec_u} C F M (ec31920_2212_1_29.{ec_u} C F M (@Distrib.toMul.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@instDistribOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_52.{ec_u} C F ec_h0 ec_h1 M inst inst_1))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_59 :
    (Y : AlgebraicGeometry.Scheme.{0}) → LE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (ec31920_2212_1_34 Y)) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) ↦ @Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (ec31920_2212_1_34 Y)) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (ec31920_2212_1_34 Y)) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (ec31920_2212_1_34 Y)) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (ec31920_2212_1_34 Y)) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (ec31920_2212_1_34 Y)) (ec31920_2212_1_44 Y)))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_60.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1), @IsLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@CommRing.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_47.{ec_u} C F ec_h0 ec_h1 M inst inst_1))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @ValuationRing.isLocalRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_47.{ec_u} C F ec_h0 ec_h1 M inst inst_1) (ec31920_2212_1_50.{ec_u} C F ec_h0 ec_h1 M inst_1) (@ValuationRing.toPreValuationRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_47.{ec_u} C F ec_h0 ec_h1 M inst inst_1) (ec31920_2212_1_48.{ec_u} C F ec_h0 ec_h1 M inst inst_1) (@ValuationRing.of_field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_43.{ec_u} C F ec_h0 ec_h1 M inst inst_1)))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_61 :
    (Y : AlgebraicGeometry.Scheme.{0}) → @TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (ec31920_2212_1_34 Y) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) ↦ @Top.top.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (ec31920_2212_1_34 Y)) (@OrderTop.toTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (ec31920_2212_1_34 Y)) (ec31920_2212_1_59 Y) (@BoundedOrder.toOrderTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (ec31920_2212_1_34 Y)) (ec31920_2212_1_59 Y) (@CompleteLattice.toBoundedOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (ec31920_2212_1_26 Y)) (ec31920_2212_1_34 Y)) (ec31920_2212_1_44 Y))))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_62.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) → (Y : AlgebraicGeometry.Scheme.{0}) → @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F inst (ec31920_2212_1_9.{ec_u} C F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst_1))) → AlgebraicGeometry.Scheme.Raw.{0} Y → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (Y : AlgebraicGeometry.Scheme.{0}) (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F inst (ec31920_2212_1_9.{ec_u} C F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst_1)))) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (AlgebraicGeometry.Scheme.Raw.{0} Y) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_51 Y) (ec31920_2212_1_55.{ec_u} C F ec_h0 ec_h1 M inst inst_1)) (AlgebraicGeometry.Scheme.Raw.{0} Y) (fun (x : AlgebraicGeometry.Scheme.Raw.{0} Y) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@RingHom.instFunLike.{0, 0} (AlgebraicGeometry.Scheme.Raw.{0} Y) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_51 Y) (ec31920_2212_1_55.{ec_u} C F ec_h0 ec_h1 M inst inst_1)) (@AlgebraicGeometry.Scheme.pt.eval.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_47.{ec_u} C F ec_h0 ec_h1 M inst inst_1) (ec31920_2212_1_60.{ec_u} C F ec_h0 ec_h1 M inst inst_1) y)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_63 :
    (Y : AlgebraicGeometry.Scheme.{0}) → OAI.NumberTheory.EffectiveVojta.Generator Y → AlgebraicGeometry.Scheme.Modules.{0} Y :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ ec31920_2212_1_18 Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_67 :
    (Y : AlgebraicGeometry.Scheme.{0}) → (G : OAI.NumberTheory.EffectiveVojta.Generator Y) → Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G) → AddCommGrpCat.carrier.{0} (@CategoryTheory.Functor.obj.{0, 0, 0, 1} (Opposite.{1} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))) (@CategoryTheory.Category.opposite.{0, 0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.smallCategory.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instPartialOrder.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))) Ab.{0} AddCommGrpCat.instCategory.{0} (@AlgebraicGeometry.Scheme.Modules.presheaf.{0} Y (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G)) (@Opposite.op.{1} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Top.top.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@OrderTop.toTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@BoundedOrder.toOrderTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@CompleteLattice.toBoundedOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))))))))) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ ec31920_2212_1_17 Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_68.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_2212_1_35.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_69.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_2212_1_20.{ec_u} C F M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_70.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_2212_1_49.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_71.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_2212_1_45.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_72.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (Y : AlgebraicGeometry.Scheme.{0}) → (G : OAI.NumberTheory.EffectiveVojta.Generator Y) → (Fin (ec31920_2212_1_19 Y G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ ec31920_2212_1_39.{ec_u} C F M Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_73.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_2212_1_32.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_75.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_2212_1_31.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_76.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_2212_1_33.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_77.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → Semiring.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_78.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_57.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_80.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) → @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_54.{ec_u} C F ec_h0 ec_h1 M inst inst_1) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_56.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_81.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1 → CommRing.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_47.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_82.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) → (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) → (Y : AlgebraicGeometry.Scheme.{0}) → @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F inst (ec31920_2212_1_9.{ec_u} C F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst_1))) → AlgebraicGeometry.Scheme.Raw.{0} Y → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (Y : AlgebraicGeometry.Scheme.{0}) (y : @AlgebraicGeometry.Scheme.pt.{0} Y (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingTyOfRingLaws.{ec_u} C M F inst (ec31920_2212_1_9.{ec_u} C F ec_h0) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.toRingLaws.{ec_u} C M F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.toFieldLaws.{ec_u} C M F ec_h0 ec_h1 inst_1)))) ↦ ec31920_2212_1_62.{ec_u} C F ec_h0 ec_h1 M inst inst_1 Y y

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_83.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_2212_1_71.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_84.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_2212_1_75.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_85.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_2212_1_73.{ec_u} C F ec_h0 ec_h1 M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_86.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Place.{ec_u} C M F ec_h0 ec_h1 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (μ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_84.{ec_u} C F ec_h0 ec_h1 M μ

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_89 :
    (Y : AlgebraicGeometry.Scheme.{0}) → (G : OAI.NumberTheory.EffectiveVojta.Generator Y) → Fin (@OAI.NumberTheory.EffectiveVojta.Generator.n Y G) → AddCommGrpCat.carrier.{0} (@CategoryTheory.Functor.obj.{0, 0, 0, 1} (Opposite.{1} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))) (@CategoryTheory.Category.opposite.{0, 0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.smallCategory.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instPartialOrder.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))) Ab.{0} AddCommGrpCat.instCategory.{0} (@AlgebraicGeometry.Scheme.Modules.presheaf.{0} Y (@OAI.NumberTheory.EffectiveVojta.Generator.L Y G)) (@Opposite.op.{1} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Top.top.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@OrderTop.toTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@BoundedOrder.toOrderTop.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Preorder.toLE.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@PartialOrder.toPreorder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@SemilatticeSup.toPartialOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@Lattice.toSemilatticeSup.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@CompleteLattice.toLattice.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))))))))) (@CompleteLattice.toBoundedOrder.{0} (@TopologicalSpace.Opens.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))) (@TopologicalSpace.Opens.instCompleteLattice.{0} (TopCat.carrier.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y))))) (TopCat.str.{0} (@AlgebraicGeometry.PresheafedSpace.carrier.{0, 1, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (@AlgebraicGeometry.SheafedSpace.toPresheafedSpace.{1, 0, 0} CommRingCat.{0} CommRingCat.instCategory.{0} (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace.{0} (AlgebraicGeometry.Scheme.toLocallyRingedSpace.{0} Y)))))))))))) :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ ec31920_2212_1_67 Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
@[reducible, expose] noncomputable def ec31920_2212_1_90.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → LE.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.real.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec31920_2212_1_68.{ec_u} C M

end OAI.NumberTheory.EffectiveVojta.HeightReading
end
end
end


