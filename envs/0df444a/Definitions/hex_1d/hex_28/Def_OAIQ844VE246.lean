-- Prove2me | Definitions.hex_1d.hex_28.Def_OAIQ844VE246
-- name    : OAIQ844VE246
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T19:08:39.636969+00:00
-- url     : https://prove2.me/theorems/1d2852f6-7066-5abd-ab5a-8d7f5bfe2127
-- title:
--   Definitions bundle OAIQ844VE246 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 230 declarations of OpenAI's Lean: 202 definitions and 28 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Geometry.Price`, `OAI.NumberTheory.EffectiveVojta.ManySortedModel.evals`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_181`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_182`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_183`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_184`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_185`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_186`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_187`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_188`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_189`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_190`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_191`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_192`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_193`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_194`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_195`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_196`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_197`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_198`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_199`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_201`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_202`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_203`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_204`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_205`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_206`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_2456_1_207`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_3610_1_0`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_3610_1_1`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_3610_1_10`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_3610_1_100`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_3610_1_101`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_3610_1_102`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_3610_1_103`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_3610_1_104`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_3610_1_106`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_3610_1_107`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_3610_1_108`, `OAI.NumberTheory.EffectiveVojta.Poly.ec46982_3610_1_109` and 162 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_FinitePresentations`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/FinitePresentations.lean), [`EffectiveVojta_Geometry_GenericPointInequality`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Geometry/GenericPointInequality.lean), `NumberTheory_EffectiveVojta_Algorithm_Violation`, [`Transcendence_RingSh_Restriction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/RingSh/Restriction.lean), [`Vojta_Comparison_LineBundle`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Comparison/LineBundle.lean), [`Vojta_Geometry_Comparison_LineBundles`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Comparison/LineBundles.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE228` and `OAIQ844VE229` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE260` and `OAIQ844VE261`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Logic.Denumerable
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
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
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
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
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
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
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
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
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
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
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
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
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
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Flat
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
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_6d.hex_27.Def_OAIQ844VE228
import Definitions.hex_36.hex_97.Def_OAIQ844VE229

section
-- module Solutions.OAIQ844VE.EffectiveVojta_FinitePresentations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instCoeFunForallPlaceR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instIsOrderedAddMonoid _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Hom.instCoeFunForallTy _root_.OAI.NumberTheory.EffectiveVojta.instEmbedsRat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

namespace Poly

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_124.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a b : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) a b → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) b a :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.symm.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_155.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_2456_1_128.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_156.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a b : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) a b → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) b a :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_2456_1_124.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_176.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_2456_1_155.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_177.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a b : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) a b → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) b a :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_2456_1_156.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_181.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_162.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_182.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_159.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_183.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_2456_1_160.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_184 :
    List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.Coeff → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  fun (p : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) (l : List.{0} Nat) (q : OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec46982_2456_1_20 (ec46982_2456_1_175 l q) p

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_185.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_2456_1_161.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_186.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec46982_2456_1_51 ec46982_2456_1_39) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (l : List.{0} Nat) (q : OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_175 l q)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_187.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_2456_1_166.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_188.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ↦ ec46982_2456_1_171.{ec_u} C F ec_h0 M β xs p

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_189.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (l : List.{0} Nat) ↦ ec46982_2456_1_164.{ec_u} C F ec_h0 M inst inst_1 l xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_190.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (q : OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec46982_2456_1_187.{ec_u} C F ec_h0 M inst inst_1 q β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_191.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) ↦ ec46982_2456_1_170.{ec_u} C F ec_h0 M inst inst_1 β xs p

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_192.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (q : OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec46982_2456_1_158.{ec_u} C F ec_h0 M (ec46982_2456_1_179.{ec_u} C M q) β

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_193.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.prod.{ec_u} C (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (l : List.{0} Nat) (q : OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec46982_2456_1_154.{ec_u} C M (ec46982_2456_1_178.{ec_u} C M l) (ec46982_2456_1_179.{ec_u} C M q)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_194.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_2456_1_59.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) (l : List.{0} Nat) (q : OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_186.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_195.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) (l : List.{0} Nat) (q : OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec46982_2456_1_168.{ec_u} C F ec_h0 M inst inst_1 (ec46982_2456_1_184 p l q) β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_196.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (q : OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec46982_2456_1_182.{ec_u} C F ec_h0 M (ec46982_2456_1_192.{ec_u} C F ec_h0 M β q)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_197.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} Nat → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (l : List.{0} Nat) ↦ @ec46982_2456_1_173.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_173.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_178.{ec_u} C M l)) (ec46982_2456_1_183.{ec_u} C F M xs)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_198.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (l : List.{0} Nat) (q : OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec46982_2456_1_163.{ec_u} C F ec_h0 M inst inst_1 (ec46982_2456_1_167.{ec_u} C F ec_h0 M inst inst_1 (ec46982_2456_1_187.{ec_u} C F ec_h0 M inst inst_1 (ec46982_2456_1_13 (ec46982_2456_1_175 l q)) β) (ec46982_2456_1_165.{ec_u} C F ec_h0 M inst inst_1 (ec46982_2456_1_169.{ec_u} C F ec_h0 M inst inst_1 xs (ec46982_2456_1_10 (ec46982_2456_1_175 l q)))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_199.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) → List.{0} Nat → OAI.NumberTheory.EffectiveVojta.Coeff → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) (l : List.{0} Nat) (q : OAI.NumberTheory.EffectiveVojta.Coeff) ↦ ec46982_2456_1_198.{ec_u} C F ec_h0 M inst inst_1 β xs l q (ec46982_2456_1_191.{ec_u} C F ec_h0 M inst inst_1 β xs p)

omit [∀ c, Field (F c)] in
theorem ec46982_2456_1_200.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_68.{ec_u} C M ec46982_2456_1_15) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0) M → (∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_68.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_68.{ec_u} C M l))) → (∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0) M → ∀ (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_122.{ec_u} C F ec_h0 M (ec46982_2456_1_119.{ec_u} C M p) β (ec46982_2456_1_127.{ec_u} C F M xs)) (ec46982_2456_1_134.{ec_u} C F ec_h0 M inst inst_1 p β xs) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ticket : @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_68.{ec_u} C M ec46982_2456_1_15) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_2456_1_59.{ec_u} C))) (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0) M) (ticket_2 : ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_68.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_68.{ec_u} C M l))) (ticket_3 : ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (ticket_4 : ∀
    [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (ticket_5 : ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.app.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs))
    (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (ticket_6 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0) M) [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ @List.rec.{0, 0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (fun (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_122.{ec_u} C F ec_h0 M (ec46982_2456_1_119.{ec_u} C M p) β (ec46982_2456_1_127.{ec_u} C F M xs)) (ec46982_2456_1_134.{ec_u} C F ec_h0 M inst inst_1 p β xs)) (@Eq.mpr.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_122.{ec_u} C F ec_h0 M (ec46982_2456_1_119.{ec_u} C M ec46982_2456_1_15) β (ec46982_2456_1_127.{ec_u} C F M xs)) (ec46982_2456_1_137.{ec_u} C F ec_h0 M inst inst_1 β xs)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_122.{ec_u} C F ec_h0 M (ec46982_2456_1_121.{ec_u} C M) β
    (ec46982_2456_1_127.{ec_u} C F M xs)) (ec46982_2456_1_137.{ec_u} C F ec_h0 M inst inst_1 β xs)) ((by (try delta OAI.NumberTheory.EffectiveVojta.Poly); exact (@ec46982_2456_1_130.{ec_u} C M (ec46982_2456_1_116.{ec_u} C M ec46982_2456_1_15) (ec46982_2456_1_121.{ec_u} C M) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_122.{ec_u} C F ec_h0 M _a β (ec46982_2456_1_127.{ec_u} C F M xs)) (ec46982_2456_1_137.{ec_u} C F ec_h0 M inst inst_1 β xs)) ticket))) (@Eq.mpr.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_122.{ec_u} C F ec_h0 M (ec46982_2456_1_121.{ec_u} C M) β (ec46982_2456_1_127.{ec_u} C F M xs)) (ec46982_2456_1_137.{ec_u} C F ec_h0 M inst inst_1 β xs)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_122.{ec_u} C F ec_h0 M (ec46982_2456_1_121.{ec_u} C M) β (ec46982_2456_1_127.{ec_u} C F M xs)) (ec46982_2456_1_143.{ec_u} C F ec_h0 M inst inst_1)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_122.{ec_u} C F ec_h0 M (ec46982_2456_1_121.{ec_u} C M) β (ec46982_2456_1_127.{ec_u} C F M xs)) (ec46982_2456_1_137.{ec_u} C F ec_h0 M inst inst_1 β xs)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_122.{ec_u} C F ec_h0 M (ec46982_2456_1_121.{ec_u} C M) β
    (ec46982_2456_1_127.{ec_u} C F M xs)) (ec46982_2456_1_143.{ec_u} C F ec_h0 M inst inst_1))) (@ec46982_2456_1_128.{ec_u} C F M (ec46982_2456_1_137.{ec_u} C F ec_h0 M inst inst_1 β xs) (ec46982_2456_1_143.{ec_u} C F ec_h0 M inst inst_1) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_122.{ec_u} C F ec_h0 M (ec46982_2456_1_121.{ec_u} C M) β (ec46982_2456_1_127.{ec_u} C F M xs)) _a) (@OAI.NumberTheory.EffectiveVojta.Poly.eval_nil (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_129.{ec_u} C F ec_h0 M inst inst_1) β xs))) (ticket_1 β (ec46982_2456_1_127.{ec_u} C F M xs)))) (fun (z : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (p : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) (ih : @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_122.{ec_u} C F ec_h0 M (ec46982_2456_1_119.{ec_u} C M p) β (ec46982_2456_1_127.{ec_u} C F M xs)) (ec46982_2456_1_134.{ec_u} C F ec_h0 M inst inst_1 p β xs)) ↦ @Prod.casesOn.{0, 0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (fun (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_162.{ec_u} C F ec_h0 M (ec46982_2456_1_153.{ec_u} C M (ec46982_2456_1_172 p x)) β (ec46982_2456_1_160.{ec_u} C F M xs))
    (ec46982_2456_1_168.{ec_u} C F ec_h0 M inst inst_1 (ec46982_2456_1_172 p x) β xs)) z fun (l : List.{0} Nat) (q : OAI.NumberTheory.EffectiveVojta.Coeff) ↦ @Eq.mpr.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_153.{ec_u} C M (ec46982_2456_1_184 p l q)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_195.{ec_u} C F ec_h0 M inst inst_1 β xs p l q)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_194.{ec_u} C M p l q) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_195.{ec_u} C F ec_h0 M inst inst_1 β xs p l q)) ((by (try delta OAI.NumberTheory.EffectiveVojta.Poly); exact (@ec46982_2456_1_130.{ec_u} C M (ec46982_2456_1_152.{ec_u} C M (ec46982_2456_1_184 p l q)) (ec46982_2456_1_194.{ec_u} C M p l q) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M _a β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_195.{ec_u} C F ec_h0 M inst inst_1 β xs p l q)) (ticket_2 (ec46982_2456_1_175 l q) p)))) (@Eq.mpr.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_194.{ec_u} C M p l q) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_195.{ec_u} C F ec_h0 M inst inst_1 β xs p l q))
    (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_195.{ec_u} C F ec_h0 M inst inst_1 β xs p l q)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_194.{ec_u} C M p l q) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_195.{ec_u} C F ec_h0 M inst inst_1 β xs p l q)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_195.{ec_u} C F ec_h0 M inst inst_1 β xs p l q))) (@congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) Prop (ec46982_2456_1_186.{ec_u} C M l q) (ec46982_2456_1_193.{ec_u} C M l q) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M _a (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_195.{ec_u} C F ec_h0 M inst inst_1 β xs p l q))
    (ticket_3 l q))) (@Eq.mpr.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_195.{ec_u} C F ec_h0 M inst inst_1 β xs p l q)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_199.{ec_u} C F ec_h0 M inst inst_1 β xs p l q)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_195.{ec_u} C F ec_h0 M inst inst_1 β xs p l q)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_199.{ec_u} C F ec_h0 M inst inst_1 β xs p l q))) (@ec46982_2456_1_176.{ec_u} C F M (ec46982_2456_1_195.{ec_u} C F ec_h0 M inst inst_1 β xs p l q) (ec46982_2456_1_199.{ec_u} C F ec_h0 M inst inst_1 β xs p l q) (fun
    (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) _a) (@OAI.NumberTheory.EffectiveVojta.Poly.eval_cons (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_129.{ec_u} C F ec_h0 M inst inst_1) (ec46982_2456_1_175 l q) p β xs))) (@Eq.mpr.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_199.{ec_u} C F ec_h0 M inst inst_1 β xs p l q)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_198.{ec_u} C F ec_h0 M inst inst_1 β xs l q (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p))) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs))
    (ec46982_2456_1_199.{ec_u} C F ec_h0 M inst inst_1 β xs p l q)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_198.{ec_u} C F ec_h0 M inst inst_1 β xs l q (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p)))) (@ec46982_2456_1_176.{ec_u} C F M (ec46982_2456_1_191.{ec_u} C F ec_h0 M inst inst_1 β xs p) (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_198.{ec_u} C F ec_h0 M inst inst_1 β xs l q _a)) (@ec46982_2456_1_177.{ec_u} C F M (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p) (ec46982_2456_1_191.{ec_u} C F ec_h0 M inst inst_1 β xs p) ih))) ((by (try delta Prod.snd List.prod AddMonoidWithOne.toOne AddGroupWithOne.toAddMonoidWithOne Ring.toAddGroupWithOne DivisionRing.toRing Field.toDivisionRing List.map Option.getD GetElem?.getElem? LT.lt instLTNat List.length List.instGetElem?NatLtLength OfNat.ofNat Zero.toOfNat0 MulZeroClass.toZero instMulZeroClassOfSemiring Prod.fst Option.getD.match_1); exact (@Eq.mpr.{0} (@Eq.{1}
    (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_185.{ec_u} C F ec_h0 M (ec46982_2456_1_182.{ec_u} C F ec_h0 M (ec46982_2456_1_190.{ec_u} C F ec_h0 M inst inst_1 β q) (ec46982_2456_1_189.{ec_u} C F ec_h0 M inst inst_1 xs l)) (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p))) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_185.{ec_u} C F ec_h0 M (ec46982_2456_1_196.{ec_u} C F ec_h0 M β q (ec46982_2456_1_189.{ec_u} C F ec_h0 M inst inst_1 xs l)) (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p))) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_185.{ec_u} C F ec_h0 M (ec46982_2456_1_182.{ec_u} C F ec_h0 M (ec46982_2456_1_190.{ec_u} C F ec_h0 M inst inst_1 β q) (ec46982_2456_1_189.{ec_u} C F ec_h0 M inst inst_1 xs l)) (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p))) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)
    (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_185.{ec_u} C F ec_h0 M (ec46982_2456_1_196.{ec_u} C F ec_h0 M β q (ec46982_2456_1_189.{ec_u} C F ec_h0 M inst inst_1 xs l)) (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p)))) (@ec46982_2456_1_176.{ec_u} C F M (ec46982_2456_1_190.{ec_u} C F ec_h0 M inst inst_1 β q) (ec46982_2456_1_192.{ec_u} C F ec_h0 M β q) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_185.{ec_u} C F ec_h0 M (ec46982_2456_1_182.{ec_u} C F ec_h0 M _a (ec46982_2456_1_189.{ec_u} C F ec_h0 M inst inst_1 xs l)) (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p))) (@ec46982_2456_1_177.{ec_u} C F M (ec46982_2456_1_192.{ec_u} C F ec_h0 M β q) (ec46982_2456_1_190.{ec_u} C F ec_h0 M inst inst_1 β q) (@ticket_4 inst inst_1 q β)))) (@Eq.mpr.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_185.{ec_u} C F ec_h0 M
    (ec46982_2456_1_196.{ec_u} C F ec_h0 M β q (ec46982_2456_1_189.{ec_u} C F ec_h0 M inst inst_1 xs l)) (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p))) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_185.{ec_u} C F ec_h0 M (ec46982_2456_1_196.{ec_u} C F ec_h0 M β q (ec46982_2456_1_197.{ec_u} C F ec_h0 M xs l)) (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p))) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_185.{ec_u} C F ec_h0 M (ec46982_2456_1_196.{ec_u} C F ec_h0 M β q (ec46982_2456_1_189.{ec_u} C F ec_h0 M inst inst_1 xs l)) (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p))) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_185.{ec_u} C F ec_h0 M (ec46982_2456_1_196.{ec_u} C F ec_h0 M β q (ec46982_2456_1_197.{ec_u} C F ec_h0 M xs l)) (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p)))) (@ec46982_2456_1_176.{ec_u} C F M
    (ec46982_2456_1_189.{ec_u} C F ec_h0 M inst inst_1 xs l) (ec46982_2456_1_197.{ec_u} C F ec_h0 M xs l) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_2456_1_181.{ec_u} C F ec_h0 M (ec46982_2456_1_174.{ec_u} C M (ec46982_2456_1_193.{ec_u} C M l q) (ec46982_2456_1_180.{ec_u} C M p)) β (ec46982_2456_1_183.{ec_u} C F M xs)) (ec46982_2456_1_185.{ec_u} C F ec_h0 M (ec46982_2456_1_196.{ec_u} C F ec_h0 M β q _a) (ec46982_2456_1_188.{ec_u} C F ec_h0 M β xs p))) (@ec46982_2456_1_177.{ec_u} C F M (ec46982_2456_1_197.{ec_u} C F ec_h0 M xs l) (ec46982_2456_1_189.{ec_u} C F ec_h0 M inst inst_1 xs l) (@ticket_5 inst inst_1 l xs)))) (ticket_6 (ec46982_2456_1_178.{ec_u} C M l) (ec46982_2456_1_179.{ec_u} C M q) (ec46982_2456_1_180.{ec_u} C M p) β (ec46982_2456_1_183.{ec_u} C F M xs)))))))))) p

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_201.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_68.{ec_u} C M ec46982_2456_1_15) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_2456_1_59.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_111.{ec_u} C F ec_h0 (ec46982_2456_1_200.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_202.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_89.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_112.{ec_u} C F ec_h0 (ec46982_2456_1_201.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_203.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (l : List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_64.{ec_u} C)) (ec46982_2456_1_106.{ec_u} C M (ec46982_2456_1_20 x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_2456_1_59.{ec_u} C) (ec46982_2456_1_66.{ec_u} C M x) (ec46982_2456_1_106.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_113.{ec_u} C F ec_h0 (ec46982_2456_1_202.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_204.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : List.{0} Nat) (y : OAI.NumberTheory.EffectiveVojta.Coeff), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_2456_1_59.{ec_u} C)) (ec46982_2456_1_66.{ec_u} C M (ec46982_2456_1_12 x y)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.pair.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_49.{ec_u} C) (ec46982_2456_1_45.{ec_u} C M x) (ec46982_2456_1_57.{ec_u} C M y))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_108.{ec_u} C F ec_h0 (ec46982_2456_1_203.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_205.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (q : OAI.NumberTheory.EffectiveVojta.Coeff) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalCoeff.{ec_u} C M F ec_h0 (ec46982_2456_1_57.{ec_u} C M q) β) (@OAI.NumberTheory.EffectiveVojta.Coeff.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) q β)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_105.{ec_u} C F ec_h0 (ec46982_2456_1_204.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_206.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (l : List.{0} Nat) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_0.{ec_u} C F) F (@ec46982_2456_1_99.{ec_u} C M (ec46982_2456_1_38.{ec_u} C) (ec46982_2456_1_22.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.fn.{ec_u} C M (ec46982_2456_1_48.{ec_u} C F) ec46982_2456_1_23 (ec46982_2456_1_28.{ec_u} C F ec_h0)) (ec46982_2456_1_45.{ec_u} C M l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.varsEval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) l xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_103.{ec_u} C F ec_h0 (ec46982_2456_1_205.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_2456_1_207.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_2456_1_94.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_2456_1_67.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_2456_1_101.{ec_u} C F ec_h0 (ec46982_2456_1_206.{ec_u} C F ec_h0)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (p : Poly) (β : M.ty F) (xs : List (M.ty F)),
        M.evalPoly (M.quote p) β (M.list xs) = p.eval β xs := by
  exact (by rename_i ec_h0; exact (ec46982_2456_1_114 C F ec_h0 (ec46982_2456_1_207 C F ec_h0)))

def vals {K : Type} [Field K] (ps : List Poly) (β : K) (xs : List K) : List K :=
  ps.map (Poly.eval · β xs)

end Poly

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
variable {F} in
def ManySortedModel.evals (M : ManySortedModel C) (ps : M.ty (Fam.quote (List Poly))) (β : M.ty F)
    (xs : M.ty F.list) : M.ty F.list :=
  M.fn (Fam.quote (List Poly) ⟶ₛ F ⟶ₛ F.list ⟶ₛ F.list) ((OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat Nat (nat_lit 523348827394181860685681719) (instOfNatNat (nat_lit 523348827394181860685681719)))))
    (fun _ => Poly.vals) ps β xs

namespace Poly

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_0.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_1 :
    Primcodable.{0} Nat :=
  @Primcodable.ofDenumerable.{0} Nat Denumerable.nat

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_2.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.cons.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_3 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_4.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_5.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.nil.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_6 :
    Primcodable.{0} Int :=
  @Primcodable.ofDenumerable.{0} Int Denumerable.int

omit [∀ c, Field (F c)] in
theorem ec46982_3610_1_7 :
    Nonempty.{1} Int :=
  @instNonemptyOfInhabited.{1} Int Int.instInhabited

omit [∀ c, Field (F c)] in
theorem ec46982_3610_1_8 :
    Nonempty.{1} Nat :=
  @instNonemptyOfInhabited.{1} Nat instInhabitedNat

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_9.{ec_u} :
    (C : Type ec_u) → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_10.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_3610_1_2.{ec_u} C F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_11.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.evals.{ec_u} C F ec_h0

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_12 :
    Primcodable.{0} (List.{0} Nat) :=
  @Primcodable.list.{0} Nat ec46982_3610_1_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_13.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_3610_1_4.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_14.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec46982_3610_1_5.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_3610_1_5.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_15 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} Int Nat) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_16.{ec_u} :
    (C : Type ec_u) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) A (ec46982_3610_1_5.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec46982_3610_1_5.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_3610_1_5.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_17 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 21077731802677085789396792) (instOfNatNat (nat_lit 21077731802677085789396792)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_18.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_3610_1_13.{ec_u} C F F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_19.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_3610_1_2.{ec_u} C (ec46982_3610_1_4.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_20 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 549505719688912258187871387) (instOfNatNat (nat_lit 549505719688912258187871387)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_21 :
    OAI.NumberTheory.EffectiveVojta.Tag :=
  OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 523348827394181860685681719) (instOfNatNat (nat_lit 523348827394181860685681719)))

omit [∀ c, Field (F c)] in
theorem ec46982_3610_1_22 :
    Nonempty.{1} (List.{0} Nat) :=
  @instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} ec46982_3610_1_8

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_23 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode ec46982_3610_1_15

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_24.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_3610_1_10.{ec_u} C F (ec46982_3610_1_5.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_25.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_3610_1_13.{ec_u} C F (ec46982_3610_1_4.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_26.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (x : C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x → List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) → List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (ec_h0 x)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_27 :
    Primcodable.{0} (Prod.{0, 0} Int Nat) :=
  @Primcodable.prod.{0, 0} Int Nat ec46982_3610_1_6 ec46982_3610_1_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_28.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_3610_1_0.{ec_u} C F (ec46982_3610_1_18.{ec_u} C F)

omit [∀ c, Field (F c)] in
theorem ec46982_3610_1_29 :
    Nonempty.{1} (Prod.{0, 0} Int Nat) :=
  @instNonemptyProd.{0, 0} Int Nat ec46982_3610_1_7 ec46982_3610_1_8

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_30.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_3610_1_0.{ec_u} C F (ec46982_3610_1_25.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_31 :
    Primcodable.{0} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.RatCode ec46982_3610_1_27

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_32.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_3610_1_19.{ec_u} C F (ec46982_3610_1_24.{ec_u} C F)

omit [∀ c, Field (F c)] in
theorem ec46982_3610_1_33 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.RatCode) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} ec46982_3610_1_29

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_34 :
    OAI.NumberTheory.EffectiveVojta.Named (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec46982_3610_1_3 ec46982_3610_1_23

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_35.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec46982_3610_1_32.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_32.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec46982_3610_1_32.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_36.{ec_u} :
    (C : Type ec_u) → (F A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_32.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec46982_3610_1_32.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_37.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_32.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_32.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_32.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec46982_3610_1_32.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_38 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec46982_3610_1_34

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_39 :
    Primcodable.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @Primcodable.prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec46982_3610_1_12 ec46982_3610_1_31

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_40 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly ec46982_3610_1_38

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_41.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec46982_3610_1_9.{ec_u} C (show Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) from inferInstance) ec46982_3610_1_38

omit [∀ c, Field (F c)] in
theorem ec46982_3610_1_42 :
    Nonempty.{1} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) :=
  @instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec46982_3610_1_22 ec46982_3610_1_33

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_43 :
    Primcodable.{0} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @Primcodable.list.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec46982_3610_1_39

omit [∀ c, Field (F c)] in
theorem ec46982_3610_1_44 :
    Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} ec46982_3610_1_42

omit [∀ c, Field (F c)] in
theorem ec46982_3610_1_45 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} ec46982_3610_1_44

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_46.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec46982_3610_1_9.{ec_u} C ec46982_3610_1_44 ec46982_3610_1_38

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_47.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_3610_1_46.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_48.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec46982_3610_1_2.{ec_u} C (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_5.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_49.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_3610_1_45 ec46982_3610_1_40

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_50.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_3610_1_49.{ec_u} C) (ec46982_3610_1_30.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_51.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_3610_1_44 ec46982_3610_1_38) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_3610_1_43 ec46982_3610_1_44 ec46982_3610_1_38

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_52.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_3610_1_45 ec46982_3610_1_40) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (@Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Poly ec46982_3610_1_43) ec46982_3610_1_45 ec46982_3610_1_40

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_53.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_3610_1_47.{ec_u} C) (ec46982_3610_1_47.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_54.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec46982_3610_1_2.{ec_u} C (ec46982_3610_1_49.{ec_u} C) (ec46982_3610_1_48.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_55.{ec_u} :
    (C : Type ec_u) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec46982_3610_1_54.{ec_u} C) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec46982_3610_1_54.{ec_u} C)) A :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec46982_3610_1_54.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_56.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_3610_1_10.{ec_u} C F (ec46982_3610_1_54.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_57.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec46982_3610_1_56.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec46982_3610_1_56.{ec_u} C F)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec46982_3610_1_56.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_58.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_3610_1_19.{ec_u} C F (ec46982_3610_1_56.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_59.{ec_u} :
    (C : Type ec_u) → (F A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec46982_3610_1_58.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_60.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec46982_3610_1_58.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_61.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec46982_3610_1_58.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_62.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_3610_1_61.{ec_u} C F F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_63.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_3610_1_4.{ec_u} C F) B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (ec46982_3610_1_4.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_3610_1_61.{ec_u} C F (ec46982_3610_1_4.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_64.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_3610_1_4.{ec_u} C F) (ec46982_3610_1_4.{ec_u} C F)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (ec46982_3610_1_4.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (ec46982_3610_1_4.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_3610_1_63.{ec_u} C F (ec46982_3610_1_4.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_65.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F (ec46982_3610_1_25.{ec_u} C F)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (ec46982_3610_1_25.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_3610_1_62.{ec_u} C F (ec46982_3610_1_25.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_66.{ec_u} :
    (C : Type ec_u) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValidCode.{ec_u} C (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) (@Primcodable.list.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec46982_3610_1_39) (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} ec46982_3610_1_42) (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec46982_3610_1_34) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) ec46982_3610_1_39 ec46982_3610_1_42 ec46982_3610_1_34 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{ec_u} C (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff ec46982_3610_1_12 ec46982_3610_1_31 ec46982_3610_1_22 ec46982_3610_1_33 ec46982_3610_1_3 ec46982_3610_1_23 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C Nat ec46982_3610_1_1 ec46982_3610_1_8 OAI.NumberTheory.EffectiveVojta.instNamedNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{ec_u} C)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeList.{ec_u} C OAI.NumberTheory.EffectiveVojta.RatCode ec46982_3610_1_27 ec46982_3610_1_29 ec46982_3610_1_15 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeProd.{ec_u} C Int Nat ec46982_3610_1_6 ec46982_3610_1_1 ec46982_3610_1_7 ec46982_3610_1_8 OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeInt.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instValidCodeNat.{ec_u} C))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_67.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (ec46982_3610_1_4.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_3610_1_60.{ec_u} C F (ec46982_3610_1_4.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_3610_1_56.{ec_u} C F) (ec46982_3610_1_4.{ec_u} C F))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_68.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_3610_1_60.{ec_u} C F F (@ec46982_3610_1_57.{ec_u} C F F (ec46982_3610_1_4.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_3610_1_54.{ec_u} C) F))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_69.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (ec46982_3610_1_49.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (ec46982_3610_1_30.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @ec46982_3610_1_61.{ec_u} C F (ec46982_3610_1_49.{ec_u} C) (ec46982_3610_1_30.{ec_u} C F) (ec46982_3610_1_59.{ec_u} C F (ec46982_3610_1_50.{ec_u} C F) ec46982_3610_1_21 (ec46982_3610_1_26.{ec_u} C F ec_h0))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_70.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec46982_3610_1_5.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @ec46982_3610_1_16.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_3610_1_24.{ec_u} C F) (ec46982_3610_1_4.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec46982_3610_1_32.{ec_u} C F) (ec46982_3610_1_4.{ec_u} C F) (@ec46982_3610_1_37.{ec_u} C F (ec46982_3610_1_4.{ec_u} C F) (ec46982_3610_1_4.{ec_u} C F) (@ec46982_3610_1_37.{ec_u} C F F (ec46982_3610_1_25.{ec_u} C F) (@ec46982_3610_1_37.{ec_u} C F (ec46982_3610_1_49.{ec_u} C) (ec46982_3610_1_30.{ec_u} C F) (ec46982_3610_1_36.{ec_u} C F (ec46982_3610_1_50.{ec_u} C F) ec46982_3610_1_21 (ec46982_3610_1_26.{ec_u} C F ec_h0)) (ec46982_3610_1_36.{ec_u} C F (ec46982_3610_1_47.{ec_u} C) ec46982_3610_1_20 fun (x : C) ↦ @List.nil.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec46982_3610_1_46.{ec_u} C) x))) (@ec46982_3610_1_35.{ec_u} C F F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec46982_3610_1_24.{ec_u} C F) F (ec46982_3610_1_4.{ec_u} C F) (@ec46982_3610_1_14.{ec_u} C F)))) (@ec46982_3610_1_35.{ec_u} C F (ec46982_3610_1_4.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_3610_1_24.{ec_u} C F) (ec46982_3610_1_4.{ec_u} C F)))) (ec46982_3610_1_36.{ec_u} C F (ec46982_3610_1_4.{ec_u} C F) ec46982_3610_1_20 fun (x : C) ↦ @List.nil.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_71.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (ec46982_3610_1_49.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_3610_1_60.{ec_u} C F (ec46982_3610_1_49.{ec_u} C) (@ec46982_3610_1_57.{ec_u} C F (ec46982_3610_1_49.{ec_u} C) (ec46982_3610_1_4.{ec_u} C F) (@ec46982_3610_1_55.{ec_u} C (ec46982_3610_1_49.{ec_u} C) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_3610_1_48.{ec_u} C) (ec46982_3610_1_49.{ec_u} C))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_72.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (ec46982_3610_1_46.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_3610_1_60.{ec_u} C F (ec46982_3610_1_46.{ec_u} C) (@ec46982_3610_1_57.{ec_u} C F (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_4.{ec_u} C F) (@ec46982_3610_1_55.{ec_u} C (ec46982_3610_1_46.{ec_u} C) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec46982_3610_1_48.{ec_u} C) (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_49.{ec_u} C) (@ec46982_3610_1_14.{ec_u} C (ec46982_3610_1_46.{ec_u} C)))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_73.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec46982_3610_1_5.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @ec46982_3610_1_16.{ec_u} C (ec46982_3610_1_46.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_3610_1_48.{ec_u} C) (ec46982_3610_1_49.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_3610_1_54.{ec_u} C) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_3610_1_56.{ec_u} C F) (ec46982_3610_1_4.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec46982_3610_1_58.{ec_u} C F) (ec46982_3610_1_4.{ec_u} C F) (ec46982_3610_1_64.{ec_u} C F (ec46982_3610_1_65.{ec_u} C F (ec46982_3610_1_69.{ec_u} C F ec_h0 (@ec46982_3610_1_61.{ec_u} C F (ec46982_3610_1_47.{ec_u} C) (ec46982_3610_1_47.{ec_u} C) (@ec46982_3610_1_61.{ec_u} C F (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_53.{ec_u} C) (ec46982_3610_1_59.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_53.{ec_u} C)) ec46982_3610_1_17 fun (x : C) ↦ @List.cons.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec46982_3610_1_46.{ec_u} C) x)) (ec46982_3610_1_72.{ec_u} C F)) (ec46982_3610_1_71.{ec_u} C F))) (ec46982_3610_1_68.{ec_u} C F)) (ec46982_3610_1_67.{ec_u} C F)) (ec46982_3610_1_64.{ec_u} C F (ec46982_3610_1_65.{ec_u} C F (ec46982_3610_1_59.{ec_u} C F (ec46982_3610_1_30.{ec_u} C F) ec46982_3610_1_17 fun (x : C) ↦ @List.cons.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x)) (@ec46982_3610_1_63.{ec_u} C F F (@ec46982_3610_1_62.{ec_u} C F (ec46982_3610_1_18.{ec_u} C F) (@ec46982_3610_1_61.{ec_u} C F (ec46982_3610_1_41.{ec_u} C) (ec46982_3610_1_28.{ec_u} C F) (ec46982_3610_1_59.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_3610_1_41.{ec_u} C) (ec46982_3610_1_28.{ec_u} C F)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 610393006326847924285333219) (instOfNatNat (nat_lit 610393006326847924285333219)))) fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (ec_h0 x)) (ec46982_3610_1_72.{ec_u} C F)) (ec46982_3610_1_68.{ec_u} C F)) (ec46982_3610_1_67.{ec_u} C F))) (ec46982_3610_1_64.{ec_u} C F (ec46982_3610_1_65.{ec_u} C F (ec46982_3610_1_69.{ec_u} C F ec_h0 (ec46982_3610_1_71.{ec_u} C F)) (ec46982_3610_1_68.{ec_u} C F)) (ec46982_3610_1_67.{ec_u} C F)))))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_74.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_3610_1_45 ec46982_3610_1_40) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_3610_1_52.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_75.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_76.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs)))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs)))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_77.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_52.{ec_u} C M (@List.nil.{0} OAI.NumberTheory.EffectiveVojta.Poly)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_3610_1_46.{ec_u} C))) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_52.{ec_u} C M (@List.nil.{0} OAI.NumberTheory.EffectiveVojta.Poly)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_3610_1_46.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs)))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_52.{ec_u} C M (@List.nil.{0} OAI.NumberTheory.EffectiveVojta.Poly)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_3610_1_46.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs))))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_78.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (∀ (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_52.{ec_u} C M (@List.nil.{0} OAI.NumberTheory.EffectiveVojta.Poly)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_3610_1_46.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs)))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_52.{ec_u} C M (@List.nil.{0} OAI.NumberTheory.EffectiveVojta.Poly)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_3610_1_46.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.of_forall.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_52.{ec_u} C M (@List.nil.{0} OAI.NumberTheory.EffectiveVojta.Poly)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_3610_1_46.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs)))))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_79.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_52.{ec_u} C M (@List.nil.{0} OAI.NumberTheory.EffectiveVojta.Poly)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_3610_1_46.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs))))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs)))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_3610_1_77.{ec_u} C F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote_nil.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_3610_1_43 ec46982_3610_1_44 ec46982_3610_1_38 (ec46982_3610_1_66.{ec_u} C))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_80.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0) M → @OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs)))) M) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_3610_1_76.{ec_u} C F ec_h0 (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0) fun (c : C) (β : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (arg : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @Eq.refl.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c) (@List.nil.{0} OAI.NumberTheory.EffectiveVojta.Poly) β arg))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_81.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0) M → ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.transfer.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0) fun (c : C) (arg : OAI.NumberTheory.EffectiveVojta.Poly) (arg_1 : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (arg_2 : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @Eq.refl.{1} (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c) (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly arg arg_1) β arg_2))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_82.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C A) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_83.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C A) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_84.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_3610_1_45 ec46982_3610_1_40) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_3610_1_52.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_85.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_3610_1_44 ec46982_3610_1_38) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_3610_1_51.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_86.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_3610_1_83.{ec_u} C M F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_87.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_3610_1_82.{ec_u} C M F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_88.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_89.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_3610_1_88.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_90.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @List.cons.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_91.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_3610_1_46.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_3610_1_83.{ec_u} C M (ec46982_3610_1_46.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_92.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_3610_1_45 ec46982_3610_1_40) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_3610_1_84.{ec_u} C M (@List.nil.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_93.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_3610_1_11.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_94.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_3610_1_46.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_3610_1_46.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_3610_1_82.{ec_u} C M (ec46982_3610_1_46.{ec_u} C)

omit [∀ c, Field (F c)] in
theorem ec46982_3610_1_95.{ec_u} :
    ∀ (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C) → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) Prop

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_96.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → Field.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1

omit [∀ c, Field (F c)] in
theorem ec46982_3610_1_97.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F) → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) Prop

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_98.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_3610_1_88.{ec_u} C F M (@List.nil.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_99.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_3610_1_96.{ec_u} C F ec_h0 M inst inst_1)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_100.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_3610_1_96.{ec_u} C F ec_h0 M inst inst_1)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_101.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_3610_1_45 ec46982_3610_1_40) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_3610_1_84.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_102 :
    OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly :=
  fun (p : OAI.NumberTheory.EffectiveVojta.Poly) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ @List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly p ps

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_103.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_3610_1_45 ec46982_3610_1_40) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_3610_1_101.{ec_u} C M ps

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_104.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_3610_1_88.{ec_u} C F M

omit [∀ c, Field (F c)] in
theorem ec46982_3610_1_105.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a₁ a₂ : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)} (f : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F) → Prop), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec46982_3610_1_97.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_106.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_3610_1_44 ec46982_3610_1_38) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_3610_1_85.{ec_u} C M p

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_107.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_3610_1_87.{ec_u} C F M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_108.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat)))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_3610_1_93.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_109.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ ec46982_3610_1_89.{ec_u} C F M xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_110.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_3610_1_45 ec46982_3610_1_40) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_3610_1_101.{ec_u} C M (ec46982_3610_1_102 p ps)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_111.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ ec46982_3610_1_100.{ec_u} C F ec_h0 M inst inst_1

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_112.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_3610_1_99.{ec_u} C F ec_h0 M inst inst_1 p β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_113.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_3610_1_111.{ec_u} C F ec_h0 M inst inst_1 ps β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_114.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_3610_1_46.{ec_u} C)) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (p : OAI.NumberTheory.EffectiveVojta.Poly) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_3610_1_94.{ec_u} C M (ec46982_3610_1_106.{ec_u} C M p) (ec46982_3610_1_103.{ec_u} C M ps)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_115.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_3610_1_104.{ec_u} C F M (ec46982_3610_1_113.{ec_u} C F ec_h0 M inst inst_1 β xs ps)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_116.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_3610_1_107.{ec_u} C F M (ec46982_3610_1_112.{ec_u} C F ec_h0 M inst inst_1 β xs p)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_117.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_106.{ec_u} C M p) β (ec46982_3610_1_109.{ec_u} C F M xs)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_118.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_103.{ec_u} C M ps) β (ec46982_3610_1_109.{ec_u} C F M xs)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_119.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : OAI.NumberTheory.EffectiveVojta.Poly) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_3610_1_104.{ec_u} C F M (ec46982_3610_1_90.{ec_u} C F M (ec46982_3610_1_112.{ec_u} C F ec_h0 M inst inst_1 β xs p) (ec46982_3610_1_113.{ec_u} C F ec_h0 M inst inst_1 β xs ps))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_120.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → OAI.NumberTheory.EffectiveVojta.Poly → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : OAI.NumberTheory.EffectiveVojta.Poly) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_3610_1_116.{ec_u} C F ec_h0 M inst inst_1 β xs p (ec46982_3610_1_115.{ec_u} C F ec_h0 M inst inst_1 β xs ps)

omit [∀ c, Field (F c)] in
theorem ec46982_3610_1_121.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_52.{ec_u} C M (@List.nil.{0} OAI.NumberTheory.EffectiveVojta.Poly)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_3610_1_46.{ec_u} C)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0) M → (∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_52.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_52.{ec_u} C M l))) → (∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0) M → ∀ (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_93.{ec_u} C F ec_h0 M (ec46982_3610_1_84.{ec_u} C M ps) β (ec46982_3610_1_89.{ec_u} C F M xs)) (ec46982_3610_1_88.{ec_u} C F M (ec46982_3610_1_100.{ec_u} C F ec_h0 M inst inst_1 ps β xs)) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ticket : @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_52.{ec_u} C M (@List.nil.{0} OAI.NumberTheory.EffectiveVojta.Poly)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_3610_1_46.{ec_u} C))) (ticket_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0) M) (ticket_2 : ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_52.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_52.{ec_u} C M l))) (ticket_3 : ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (ticket_4 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0) M) [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ @List.rec.{0, 0} OAI.NumberTheory.EffectiveVojta.Poly (fun (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_93.{ec_u} C F ec_h0 M (ec46982_3610_1_84.{ec_u} C M ps) β (ec46982_3610_1_89.{ec_u} C F M xs)) (ec46982_3610_1_88.{ec_u} C F M (ec46982_3610_1_100.{ec_u} C F ec_h0 M inst inst_1 ps β xs))) ((by (try delta OAI.NumberTheory.EffectiveVojta.Poly.vals OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws); exact (@Eq.mpr.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_93.{ec_u} C F ec_h0 M (ec46982_3610_1_92.{ec_u} C M) β (ec46982_3610_1_89.{ec_u} C F M xs)) (ec46982_3610_1_98.{ec_u} C F M)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_93.{ec_u} C F ec_h0 M (ec46982_3610_1_91.{ec_u} C M) β (ec46982_3610_1_89.{ec_u} C F M xs)) (ec46982_3610_1_98.{ec_u} C F M)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_93.{ec_u} C F ec_h0 M (ec46982_3610_1_92.{ec_u} C M) β (ec46982_3610_1_89.{ec_u} C F M xs)) (ec46982_3610_1_98.{ec_u} C F M)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_93.{ec_u} C F ec_h0 M (ec46982_3610_1_91.{ec_u} C M) β (ec46982_3610_1_89.{ec_u} C F M xs)) (ec46982_3610_1_98.{ec_u} C F M))) (@ec46982_3610_1_95.{ec_u} C M (ec46982_3610_1_92.{ec_u} C M) (ec46982_3610_1_91.{ec_u} C M) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_93.{ec_u} C F ec_h0 M _a β (ec46982_3610_1_89.{ec_u} C F M xs)) (ec46982_3610_1_98.{ec_u} C F M)) ticket)) (@Eq.mpr.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_93.{ec_u} C F ec_h0 M (ec46982_3610_1_91.{ec_u} C M) β (ec46982_3610_1_89.{ec_u} C F M xs)) (ec46982_3610_1_98.{ec_u} C F M)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_93.{ec_u} C F ec_h0 M (ec46982_3610_1_91.{ec_u} C M) β (ec46982_3610_1_89.{ec_u} C F M xs)) (ec46982_3610_1_86.{ec_u} C F M)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_93.{ec_u} C F ec_h0 M (ec46982_3610_1_91.{ec_u} C M) β (ec46982_3610_1_89.{ec_u} C F M xs)) (ec46982_3610_1_98.{ec_u} C F M)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_93.{ec_u} C F ec_h0 M (ec46982_3610_1_91.{ec_u} C M) β (ec46982_3610_1_89.{ec_u} C F M xs)) (ec46982_3610_1_86.{ec_u} C F M))) (@ec46982_3610_1_97.{ec_u} C F M (ec46982_3610_1_98.{ec_u} C F M) (ec46982_3610_1_86.{ec_u} C F M) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_93.{ec_u} C F ec_h0 M (ec46982_3610_1_91.{ec_u} C M) β (ec46982_3610_1_89.{ec_u} C F M xs)) _a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_nil.{ec_u} C M F))) (ticket_1 β (ec46982_3610_1_89.{ec_u} C F M xs)))))) (fun (p : OAI.NumberTheory.EffectiveVojta.Poly) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (ih : @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_93.{ec_u} C F ec_h0 M (ec46982_3610_1_84.{ec_u} C M ps) β (ec46982_3610_1_89.{ec_u} C F M xs)) (ec46982_3610_1_88.{ec_u} C F M (ec46982_3610_1_100.{ec_u} C F ec_h0 M inst inst_1 ps β xs))) ↦ @id.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_110.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_104.{ec_u} C F M (ec46982_3610_1_111.{ec_u} C F ec_h0 M inst inst_1 (ec46982_3610_1_102 p ps) β xs))) (@Eq.mpr.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_110.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_119.{ec_u} C F ec_h0 M inst inst_1 β xs p ps)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_119.{ec_u} C F ec_h0 M inst inst_1 β xs p ps)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_110.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_119.{ec_u} C F ec_h0 M inst inst_1 β xs p ps)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_119.{ec_u} C F ec_h0 M inst inst_1 β xs p ps))) (@ec46982_3610_1_95.{ec_u} C M (ec46982_3610_1_110.{ec_u} C M p ps) (ec46982_3610_1_114.{ec_u} C M p ps) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M _a β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_119.{ec_u} C F ec_h0 M inst inst_1 β xs p ps)) (ticket_2 p ps))) (@Eq.mpr.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_119.{ec_u} C F ec_h0 M inst inst_1 β xs p ps)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_120.{ec_u} C F ec_h0 M inst inst_1 β xs p ps)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_119.{ec_u} C F ec_h0 M inst inst_1 β xs p ps)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_120.{ec_u} C F ec_h0 M inst inst_1 β xs p ps))) (@ec46982_3610_1_105.{ec_u} C F M (ec46982_3610_1_119.{ec_u} C F ec_h0 M inst inst_1 β xs p ps) (ec46982_3610_1_120.{ec_u} C F ec_h0 M inst inst_1 β xs p ps) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) _a) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list_cons.{ec_u} C M F (ec46982_3610_1_112.{ec_u} C F ec_h0 M inst inst_1 β xs p) (ec46982_3610_1_113.{ec_u} C F ec_h0 M inst inst_1 β xs ps)))) (@Eq.mpr.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_120.{ec_u} C F ec_h0 M inst inst_1 β xs p ps)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_116.{ec_u} C F ec_h0 M inst inst_1 β xs p (ec46982_3610_1_118.{ec_u} C F ec_h0 M β xs ps))) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_120.{ec_u} C F ec_h0 M inst inst_1 β xs p ps)) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_116.{ec_u} C F ec_h0 M inst inst_1 β xs p (ec46982_3610_1_118.{ec_u} C F ec_h0 M β xs ps)))) (@ec46982_3610_1_105.{ec_u} C F M (ec46982_3610_1_115.{ec_u} C F ec_h0 M inst inst_1 β xs ps) (ec46982_3610_1_118.{ec_u} C F ec_h0 M β xs ps) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_116.{ec_u} C F ec_h0 M inst inst_1 β xs p _a)) (@Eq.symm.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_118.{ec_u} C F ec_h0 M β xs ps) (ec46982_3610_1_115.{ec_u} C F ec_h0 M inst inst_1 β xs ps) ih))) (@Eq.mpr.{0} (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_116.{ec_u} C F ec_h0 M inst inst_1 β xs p (ec46982_3610_1_118.{ec_u} C F ec_h0 M β xs ps))) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_107.{ec_u} C F M (ec46982_3610_1_117.{ec_u} C F ec_h0 M β xs p) (ec46982_3610_1_118.{ec_u} C F ec_h0 M β xs ps))) (@id.{0} (@Eq.{1} Prop (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_116.{ec_u} C F ec_h0 M inst inst_1 β xs p (ec46982_3610_1_118.{ec_u} C F ec_h0 M β xs ps))) (@Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_107.{ec_u} C F M (ec46982_3610_1_117.{ec_u} C F ec_h0 M β xs p) (ec46982_3610_1_118.{ec_u} C F ec_h0 M β xs ps)))) (@congrArg.{1, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) Prop (ec46982_3610_1_112.{ec_u} C F ec_h0 M inst inst_1 β xs p) (ec46982_3610_1_117.{ec_u} C F ec_h0 M β xs p) (fun (_a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_108.{ec_u} C F ec_h0 M (ec46982_3610_1_114.{ec_u} C M p ps) β (ec46982_3610_1_109.{ec_u} C F M xs)) (ec46982_3610_1_107.{ec_u} C F M _a (ec46982_3610_1_118.{ec_u} C F ec_h0 M β xs ps))) (@Eq.symm.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec46982_3610_1_117.{ec_u} C F ec_h0 M β xs p) (ec46982_3610_1_112.{ec_u} C F ec_h0 M inst inst_1 β xs p) (@ticket_3 inst inst_1 p β xs)))) (ticket_4 (ec46982_3610_1_106.{ec_u} C M p) (ec46982_3610_1_103.{ec_u} C M ps) β (ec46982_3610_1_109.{ec_u} C F M xs))))))) ps

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_122.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_52.{ec_u} C M (@List.nil.{0} OAI.NumberTheory.EffectiveVojta.Poly)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lnil.{ec_u} C M (ec46982_3610_1_46.{ec_u} C))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_3610_1_78.{ec_u} C F ec_h0 (ec46982_3610_1_121.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_123.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_70.{ec_u} C F ec_h0)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs)))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_3610_1_79.{ec_u} C F ec_h0 (ec46982_3610_1_122.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_124.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ ec46982_3610_1_80.{ec_u} C F ec_h0 (ec46982_3610_1_123.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_125.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs)))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ (x : OAI.NumberTheory.EffectiveVojta.Poly) (l : List.{0} OAI.NumberTheory.EffectiveVojta.Poly), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_49.{ec_u} C)) (ec46982_3610_1_74.{ec_u} C M (@List.cons.{0} OAI.NumberTheory.EffectiveVojta.Poly x l)) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.lcons.{ec_u} C M (ec46982_3610_1_46.{ec_u} C) (ec46982_3610_1_51.{ec_u} C M x) (ec46982_3610_1_74.{ec_u} C M l))) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote_cons.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_3610_1_43 ec46982_3610_1_44 ec46982_3610_1_38 (ec46982_3610_1_66.{ec_u} C)) (ec46982_3610_1_124.{ec_u} C F ec_h0)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_3610_1_126.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Event.mp.{ec_u} C (fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (p : OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0 (ec46982_3610_1_51.{ec_u} C M p) β (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs)) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) p β xs)) (@OAI.NumberTheory.EffectiveVojta.Generic.cons.{ec_u} C (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.pred.{ec_u} C (ec46982_3610_1_73.{ec_u} C F ec_h0)) fun (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ∀ [inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M] [inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0] (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)), @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (ec46982_3610_1_4.{ec_u} C F)) (ec46982_3610_1_11.{ec_u} C F ec_h0 M (ec46982_3610_1_52.{ec_u} C M ps) β (ec46982_3610_1_75.{ec_u} C F M xs)) (ec46982_3610_1_75.{ec_u} C F M (@OAI.NumberTheory.EffectiveVojta.Poly.vals (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1) ps β xs))) (@OAI.NumberTheory.EffectiveVojta.Poly.shadow.{ec_u} C F ec_h0) (ec46982_3610_1_125.{ec_u} C F ec_h0)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
def vals_shadow :
    Event fun M : ManySortedModel C =>
      ∀ [M.Basic] [M.FieldLaws F] (ps : List Poly) (β : M.ty F) (xs : List (M.ty F)),
        M.evals (M.quote ps) β (M.list xs) =
          M.list (vals ps β xs) := by
  exact (by rename_i ec_h0; exact (ec46982_3610_1_81 C F ec_h0 (ec46982_3610_1_126 C F ec_h0)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_0.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.nil.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_1 :
    Primcodable.{0} Nat :=
  @Primcodable.ofDenumerable.{0} Nat Denumerable.nat

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_2.{ec_u} :
    (C : Type ec_u) → Nonempty.{1} OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Named OAI.NumberTheory.EffectiveVojta.Poly → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_3.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_4.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_5.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ @List.cons.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C)

omit [∀ c, Field (F c)] in
theorem ec46982_4716_1_6 :
    Nonempty.{1} Nat :=
  @instNonemptyOfInhabited.{1} Nat instInhabitedNat

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_7.{ec_u} :
    (C : Type ec_u) → Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_8.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_4716_1_4.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_9.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_4716_1_8.{ec_u} C F F

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_10.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_4716_1_8.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_11.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_4716_1_3.{ec_u} C F (ec46982_4716_1_9.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_12.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_4716_1_3.{ec_u} C F (ec46982_4716_1_10.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_13 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_14 :
    OAI.NumberTheory.EffectiveVojta.Named (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.Poly ec46982_4716_1_13

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_15.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec46982_4716_1_2.{ec_u} C (show Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) from inferInstance) ec46982_4716_1_13

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_16 :
    Primcodable.{0} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @Primcodable.list.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@Primcodable.prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@Primcodable.list.{0} Nat ec46982_4716_1_1) (@Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.RatCode (@Primcodable.prod.{0, 0} Int Nat (@Primcodable.ofDenumerable.{0} Int Denumerable.int) ec46982_4716_1_1)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_17.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec46982_4716_1_7.{ec_u} C (show Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) from inferInstance) ec46982_4716_1_14

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_18.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (c : C) → Zero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (c : C) ↦ @MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)))))

omit [∀ c, Field (F c)] in
theorem ec46982_4716_1_19 :
    Nonempty.{1} (List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff)) :=
  @instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} ec46982_4716_1_6) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) ec46982_4716_1_6)))

omit [∀ c, Field (F c)] in
theorem ec46982_4716_1_20 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} ec46982_4716_1_19

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_21.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec46982_4716_1_2.{ec_u} C ec46982_4716_1_19 ec46982_4716_1_13

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_22.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C (ec46982_4716_1_21.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_23.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_4716_1_22.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_24.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C :=
  fun (C : Type ec_u) ↦ ec46982_4716_1_7.{ec_u} C ec46982_4716_1_20 ec46982_4716_1_14

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_25.{ec_u} :
    (C : Type ec_u) → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) ↦ ec46982_4716_1_5.{ec_u} C (ec46982_4716_1_24.{ec_u} C) (ec46982_4716_1_0.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_26.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_4716_1_5.{ec_u} C F (ec46982_4716_1_25.{ec_u} C)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_27.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec46982_4716_1_26.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec46982_4716_1_26.{ec_u} C F)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec46982_4716_1_26.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_28.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec46982_4716_1_4.{ec_u} C F) (ec46982_4716_1_26.{ec_u} C F)) (ec46982_4716_1_4.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_4716_1_26.{ec_u} C F) (ec46982_4716_1_4.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_29.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_4716_1_5.{ec_u} C (ec46982_4716_1_4.{ec_u} C F) (ec46982_4716_1_26.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_30.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec46982_4716_1_29.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) B (ec46982_4716_1_29.{ec_u} C F)) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec46982_4716_1_29.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_31.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec46982_4716_1_29.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_4716_1_29.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec46982_4716_1_29.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_32.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_4716_1_29.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_4716_1_29.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_4716_1_29.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec46982_4716_1_29.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_33.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_4716_1_19 ec46982_4716_1_13) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_4716_1_16 ec46982_4716_1_19 ec46982_4716_1_13

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_34.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_4716_1_20 ec46982_4716_1_14) :=
  fun (C : Type ec_u) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (@Primcodable.list.{0} OAI.NumberTheory.EffectiveVojta.Poly ec46982_4716_1_16) ec46982_4716_1_20 ec46982_4716_1_14

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_35.{ec_u} :
    (C : Type ec_u) → OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C → List.{max ec_u 1} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ ec46982_4716_1_5.{ec_u} C (ec46982_4716_1_21.{ec_u} C) (ec46982_4716_1_29.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_36.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A B : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_4716_1_35.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C A B) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_4716_1_35.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_4716_1_35.{ec_u} C F) B :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.app.{ec_u} C (ec46982_4716_1_35.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_37.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → {A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C} → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (ec46982_4716_1_35.{ec_u} C F) A → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_4716_1_35.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.var.{ec_u} C (ec46982_4716_1_35.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_38.{ec_u} :
    (C : Type ec_u) → (F A : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Tag → ((c : C) → @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C A c) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_4716_1_35.{ec_u} C F) A :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec46982_4716_1_35.{ec_u} C F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_39.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec46982_4716_1_4.{ec_u} C F) (ec46982_4716_1_26.{ec_u} C F)) F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_4716_1_27.{ec_u} C F F (ec46982_4716_1_4.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_4716_1_25.{ec_u} C) F)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_40.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.{ec_u} C (ec46982_4716_1_35.{ec_u} C F) (ec46982_4716_1_21.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_4716_1_37.{ec_u} C F (ec46982_4716_1_21.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_4716_1_29.{ec_u} C F) (ec46982_4716_1_21.{ec_u} C))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_41.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.{ec_u} C (@List.cons.{max 1 ec_u} (OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec46982_4716_1_4.{ec_u} C F) (ec46982_4716_1_26.{ec_u} C F)) (ec46982_4716_1_24.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) ↦ @ec46982_4716_1_27.{ec_u} C F (ec46982_4716_1_24.{ec_u} C) (ec46982_4716_1_4.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.succ.{ec_u} C (ec46982_4716_1_25.{ec_u} C) (ec46982_4716_1_24.{ec_u} C) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.V.zero.{ec_u} C (ec46982_4716_1_0.{ec_u} C) (ec46982_4716_1_24.{ec_u} C)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_42.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.{ec_u} C (ec46982_4716_1_0.{ec_u} C) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_4716_1_0.{ec_u} C) (ec46982_4716_1_24.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_4716_1_25.{ec_u} C) F (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_4716_1_26.{ec_u} C F) (ec46982_4716_1_4.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.iff.{ec_u} C (ec46982_4716_1_29.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec46982_4716_1_29.{ec_u} C F) (@ec46982_4716_1_32.{ec_u} C F (ec46982_4716_1_4.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec46982_4716_1_32.{ec_u} C F F (ec46982_4716_1_10.{ec_u} C F) (@ec46982_4716_1_32.{ec_u} C F (ec46982_4716_1_17.{ec_u} C) (ec46982_4716_1_12.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.T.fn.{ec_u} C (ec46982_4716_1_29.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_4716_1_17.{ec_u} C) (ec46982_4716_1_12.{ec_u} C F)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 184121298420746285496273533) (instOfNatNat (nat_lit 184121298420746285496273533)))) fun (x : C) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (β : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (xs : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec46982_4716_1_4.{ec_u} C F) x) ↦ ∀ (p : OAI.NumberTheory.EffectiveVojta.Poly), @Membership.mem.{0, 0} OAI.NumberTheory.EffectiveVojta.Poly (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (@List.instMembership.{0} OAI.NumberTheory.EffectiveVojta.Poly) ps p → @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (@OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (ec_h0 x) p β xs) (@OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (ec_h0 x))))))))) (@ec46982_4716_1_31.{ec_u} C F (ec46982_4716_1_24.{ec_u} C) (ec46982_4716_1_41.{ec_u} C F))) (@ec46982_4716_1_31.{ec_u} C F F (ec46982_4716_1_39.{ec_u} C F))) (@ec46982_4716_1_31.{ec_u} C F (ec46982_4716_1_4.{ec_u} C F) (ec46982_4716_1_28.{ec_u} C F)))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.all.{ec_u} C (ec46982_4716_1_29.{ec_u} C F) (ec46982_4716_1_21.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.imp.{ec_u} C (ec46982_4716_1_35.{ec_u} C F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.truth.{ec_u} C (ec46982_4716_1_35.{ec_u} C F) (@ec46982_4716_1_36.{ec_u} C F (ec46982_4716_1_22.{ec_u} C) (@OAI.NumberTheory.EffectiveVojta.Fam.prop.{ec_u} C) (@ec46982_4716_1_36.{ec_u} C F (ec46982_4716_1_21.{ec_u} C) (ec46982_4716_1_23.{ec_u} C) (ec46982_4716_1_38.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_4716_1_21.{ec_u} C) (ec46982_4716_1_23.{ec_u} C)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 549505719688879257985871079) (instOfNatNat (nat_lit 549505719688879257985871079)))) fun (c : C) (x : @OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec46982_4716_1_21.{ec_u} C) c) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec46982_4716_1_21.{ec_u} C) c)) ↦ @Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec46982_4716_1_21.{ec_u} C) c) (List.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec46982_4716_1_21.{ec_u} C) c)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C (ec46982_4716_1_21.{ec_u} C) c)) xs x) (ec46982_4716_1_40.{ec_u} C F)) (@ec46982_4716_1_37.{ec_u} C F (ec46982_4716_1_24.{ec_u} C) (@ec46982_4716_1_30.{ec_u} C F (ec46982_4716_1_24.{ec_u} C) (ec46982_4716_1_21.{ec_u} C) (ec46982_4716_1_41.{ec_u} C F))))) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow.F.eq.{ec_u} C (ec46982_4716_1_35.{ec_u} C F) F (@ec46982_4716_1_36.{ec_u} C F (ec46982_4716_1_4.{ec_u} C F) F (@ec46982_4716_1_36.{ec_u} C F F (ec46982_4716_1_9.{ec_u} C F) (@ec46982_4716_1_36.{ec_u} C F (ec46982_4716_1_15.{ec_u} C) (ec46982_4716_1_11.{ec_u} C F) (ec46982_4716_1_38.{ec_u} C F (@OAI.NumberTheory.EffectiveVojta.Fam.arr.{ec_u} C (ec46982_4716_1_15.{ec_u} C) (ec46982_4716_1_11.{ec_u} C F)) (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 610393006326847924285333219) (instOfNatNat (nat_lit 610393006326847924285333219)))) fun (x : C) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F x) (ec_h0 x)) (ec46982_4716_1_40.{ec_u} C F)) (@ec46982_4716_1_37.{ec_u} C F F (@ec46982_4716_1_30.{ec_u} C F F (ec46982_4716_1_21.{ec_u} C) (ec46982_4716_1_39.{ec_u} C F)))) (@ec46982_4716_1_37.{ec_u} C F (ec46982_4716_1_4.{ec_u} C F) (@ec46982_4716_1_30.{ec_u} C F (ec46982_4716_1_4.{ec_u} C F) (ec46982_4716_1_21.{ec_u} C) (ec46982_4716_1_28.{ec_u} C F)))) (ec46982_4716_1_38.{ec_u} C F F (OAI.NumberTheory.EffectiveVojta.Tag.atom (@OfNat.ofNat.{0} Nat (nat_lit 1000134001253004122004737) (instOfNatNat (nat_lit 1000134001253004122004737)))) fun (c : C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@instMulZeroClassOfSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@CommSemiring.toSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Semifield.toCommSemiring.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (@Field.toSemifield.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c))))))))))))))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_43.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly ec46982_4716_1_19 ec46982_4716_1_13) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_4716_1_33.{ec_u} C M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_44.{ec_u} :
    (C : Type ec_u) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ec46982_4716_1_20 ec46982_4716_1_14) :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (ps : List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_4716_1_34.{ec_u} C M ps

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_45.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.list.{ec_u} C M F xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_46.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.quote.{ec_u} C OAI.NumberTheory.EffectiveVojta.Poly (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} (@instNonemptyOfInhabited.{1} Nat instInhabitedNat)) (@instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.RatCode List.instMonad.{0} (@instNonemptyProd.{0, 0} Int Nat (@instNonemptyOfInhabited.{1} Int Int.instInhabited) (@instNonemptyOfInhabited.{1} Nat instInhabitedNat))))) (@OAI.NumberTheory.EffectiveVojta.instNamedList (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) (@OAI.NumberTheory.EffectiveVojta.instNamedProd (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@OAI.NumberTheory.EffectiveVojta.instNamedList Nat OAI.NumberTheory.EffectiveVojta.instNamedNat) (@OAI.NumberTheory.EffectiveVojta.instNamedList OAI.NumberTheory.EffectiveVojta.RatCode (@OAI.NumberTheory.EffectiveVojta.instNamedProd Int Nat OAI.NumberTheory.EffectiveVojta.instNamedInt OAI.NumberTheory.EffectiveVojta.instNamedNat))))) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M (@OAI.NumberTheory.EffectiveVojta.Fam.list.{ec_u} C F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OAI.NumberTheory.EffectiveVojta.ManySortedModel.evalPoly.{ec_u} C M F ec_h0

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_47.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) ↦ @OAI.NumberTheory.EffectiveVojta.Poly.eval (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldTyOfFieldLaws.{ec_u} C M F inst ec_h0 inst_1)

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_48.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.instZeroTyOfTy.{ec_u} C M F (ec46982_4716_1_18.{ec_u} C F ec_h0)))

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_49.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ ec46982_4716_1_48.{ec_u} C F ec_h0 M

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_50.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0 → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldLaws.{ec_u} C M F ec_h0) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_4716_1_47.{ec_u} C F ec_h0 M inst inst_1 p β xs

omit [∀ c, Field (F c)] in
@[reducible, expose] noncomputable def ec46982_4716_1_51.{ec_u} :
    (C : Type ec_u) → (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) → ((c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) → (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F → List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) → OAI.NumberTheory.EffectiveVojta.Poly → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (β : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (xs : List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (p : OAI.NumberTheory.EffectiveVojta.Poly) ↦ ec46982_4716_1_46.{ec_u} C F ec_h0 M (ec46982_4716_1_43.{ec_u} C M p) β (ec46982_4716_1_45.{ec_u} C F M xs)

end Poly

end OAI.NumberTheory.EffectiveVojta
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Comparison_LineBundles
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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

namespace Bridge

def trivialization (L : X.Line) (x : X) :
    (sheaf L).presheaf.stalk x ≃ₗ[X.Os x] X.Os x :=
  X.modStalk L.toMod x

def eval (L : X.Line) {U : X.Opens} (s : Γ(sheaf L, U)) (x : X) (hx : x ∈ U) :
    X.Os x :=
  trivialization L x ((sheaf L).presheaf.germ U x hx s)

/-- The stalk isomorphisms are multiplication by the given units, in our bases. -/
def MulBy {L K : X.Line} (e : sheaf L ≅ sheaf K) (u : X.Rawˣ) : Prop :=
  ∀ (x : X) (a : (sheaf L).presheaf.stalk x),
    trivialization K x
      ((TopCat.Presheaf.stalkFunctor _ x).map e.hom.mapPresheaf a) =
        u.val x * trivialization L x a

end Bridge

open Bridge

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

def overEquivalence (U : Opens X) :
    ModSh.{0, v, w} (R.onSet U) ≌ SheafOfModules.{w} (R'.over U) :=
  (e.restrict U).modEquivalence.trans (Opens.sheafOfModulesEquivOver (X := TopCat.of X) U R').symm

end RingSh.Realization

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Comparison_LineBundle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instAddCommGroup _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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

open Geometry.Bridge (sheaf trivialization eval)

variable {X Y : Scheme.{0}}
variable {L L' : X.Line} {M N : X.Modules}

/-- Basic relation: L represents M. -/
def Represents (L : X.Line) (M : X.Modules) : Prop :=
  Nonempty (M ≅ sheaf L)

/-! ### Stalk coordinates -/

/-- Coordinates induced by an isomorphism ("presentation"). -/
def coord (e : M ≅ sheaf L) : StalkCoordinates M :=
  fun x => (stalkEquiv e x).trans (show stalk (sheaf L) x ≃ₗ[O x] O x from trivialization L x)

open scoped Classical

abbrev raw (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) : X.Raw :=
  rawCoord (coord e) s

/-- Coordinate in the presentation, via its map on sections. -/
theorem coord_eq (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    coord e x (germ M s x hx) = eval L (e.hom.app U s) x hx := by
  unfold coord
  rw [LinearEquiv.trans_apply, stalkEquiv_germ]
  rfl

theorem raw_coord (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    coord e x (germ M s x hx) = raw e s x :=
  by unfold raw rawCoord; erw [dite_eq_left hx]

theorem raw_eval (e : M ≅ sheaf L) {U : X.Opens} (s : Γ(M, U)) (x : X) (hx : x ∈ U) :
    raw e s x = eval L (e.hom.app U s) x hx :=
  (raw_coord ..).symm.trans (coord_eq ..)

/-! ### Line of a divisor -/

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Geometry_GenericPointInequality
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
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

/-- Sheaf version. -/
def Price (x : X.pt (M.ty F)) (L : X.Modules) (h : M.R) : Prop :=
  ∀ {A : X.Line}, Vojta.Comparison.Represents A L → AdelicPrice x A h

end OAI.NumberTheory.EffectiveVojta.Geometry
end
end

section
-- module Solutions.OAIQ844VE.NumberTheory_EffectiveVojta_Algorithm_Violation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Auxiliary proofs of OAI.NumberTheory.EffectiveVojta.Algorithm.Violation's original definitions, named here because the de-meta'd
definitions no longer make them (oai-demeta auxfix.py). -/

section

theorem _root_.ecaux87365_3 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Poly List.instMonad.{0} (@instNonemptyOfMonad.{0, 0} List.{0} (Prod.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff) List.instMonad.{0} (@instNonemptyProd.{0, 0} (List.{0} Nat) OAI.NumberTheory.EffectiveVojta.Coeff (@instNonemptyOfMonad.{0, 0} List.{0} Nat List.instMonad.{0} ecaux87365_0) ecaux87365_2))

theorem _root_.ecaux87365_4 :
    Nonempty.{1} (List.{0} OAI.NumberTheory.EffectiveVojta.Clause) :=
  @instNonemptyOfMonad.{0, 0} List.{0} OAI.NumberTheory.EffectiveVojta.Clause List.instMonad.{0} (@instNonemptyProd.{0, 0} Nat (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly))) ecaux87365_0 (@ecaux87365_1 (Prod.{0, 0} (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) (List.{0} OAI.NumberTheory.EffectiveVojta.Poly)) ecaux87365_3 (@ecaux87365_1 (List.{0} OAI.NumberTheory.EffectiveVojta.Poly) ecaux87365_3 ecaux87365_3)))

theorem _root_.ecaux87365_5 :
    Nonempty.{1} (Prod.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe) :=
  @instNonemptyProd.{0, 0} OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe ecaux87365_4 ecaux87365_4

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem OAI.EcAux.ecaux_f0e411ba81 : Nonempty (Prod OAI.NumberTheory.EffectiveVojta.HeightCode (Prod OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode)) := by
  exact (@instNonemptyProd OAI.NumberTheory.EffectiveVojta.HeightCode (Prod OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode) ecaux87365_5 (@instNonemptyProd OAI.NumberTheory.EffectiveVojta.HeightCode OAI.NumberTheory.EffectiveVojta.ContactCode ecaux87365_5 (@instNonemptyProd (List OAI.NumberTheory.EffectiveVojta.Coeff) (Prod Bool (List (Prod OAI.NumberTheory.EffectiveVojta.Recipe (List OAI.NumberTheory.EffectiveVojta.Poly)))) (@instNonemptyOfMonad List OAI.NumberTheory.EffectiveVojta.Coeff List.instMonad ecaux87365_2) (@instNonemptyProd Bool (List (Prod OAI.NumberTheory.EffectiveVojta.Recipe (List OAI.NumberTheory.EffectiveVojta.Poly))) (@instNonemptyOfInhabited Bool instInhabitedBool) (@instNonemptyOfMonad List (Prod OAI.NumberTheory.EffectiveVojta.Recipe (List OAI.NumberTheory.EffectiveVojta.Poly)) List.instMonad (@instNonemptyProd OAI.NumberTheory.EffectiveVojta.Recipe (List OAI.NumberTheory.EffectiveVojta.Poly) ecaux87365_4 ecaux87365_3))))))

end
end


