-- Prove2me | Definitions.hex_50.hex_00.Def_OAIQ844VE358
-- name    : OAIQ844VE358
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:05:07.342963+00:00
-- url     : https://prove2.me/theorems/5000bcee-93a7-5b24-bab3-ca305aa2f093
-- title:
--   Definitions bundle OAIQ844VE358 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 531 declarations of OpenAI's Lean: 518 definitions and 13 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.HeightReading.unpack`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_270`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_271`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_272`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_275`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_277`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_278`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_279`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_280`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_281`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_284`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_285`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_286`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_287`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_288`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_290`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_291`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_292`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_293`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_294`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_295`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_296`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_297`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_298`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_299`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_300`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_301`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_302`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_303`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_304`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_305`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_306`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_307`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_310`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_311`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_312`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_313`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_314`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_315`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_4551_1_316` and 478 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_HeightReading_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HeightReading/Transfer.lean), [`Transcendence_Eff_MvPolynomial`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/MvPolynomial.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE344` and `OAIQ844VE345` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE367` and `OAIQ844VE368`.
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
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.QuasiAffine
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
import Definitions.hex_84.hex_05.Def_OAIQ844VE344
import Definitions.hex_8c.hex_01.Def_OAIQ844VE345

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_MvPolynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

@[reducible] noncomputable def ec33358_4551_1_270.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_251.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_271.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_254.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_272.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → List.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (i : σ) ↦ @List.cons.{ec_u_1} σ i

@[reducible] noncomputable def ec33358_4551_1_275.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (i : σ) ↦ ec33358_4551_1_252.{ec_u_1} σ h i

@[reducible] noncomputable def ec33358_4551_1_277.{ec_u_1} :
    (σ : Type ec_u_1) → σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (i : σ) ↦ ec33358_4551_1_53.{ec_u_1} σ i ec33358_4551_1_5

@[reducible] noncomputable def ec33358_4551_1_278 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_267 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec33358_4551_1_279 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_266 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec33358_4551_1_280.{ec_u_1} :
    (σ : Type ec_u_1) → σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (i : σ) ↦ @Singleton.singleton.{ec_u_1, ec_u_1} σ (Multiset.{ec_u_1} σ) (@Multiset.instSingleton.{ec_u_1} σ) i

@[reducible] noncomputable def ec33358_4551_1_281.{ec_u_1} :
    (σ : Type ec_u_1) → σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (i : σ) ↦ ec33358_4551_1_90.{ec_u_1} σ (ec33358_4551_1_280.{ec_u_1} σ i)

@[reducible] noncomputable def ec33358_4551_1_284.{ec_u_1} :
    (σ : Type ec_u_1) → σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (i : σ) ↦ ec33358_4551_1_280.{ec_u_1} σ i

@[reducible] noncomputable def ec33358_4551_1_285.{ec_u_1} :
    (σ : Type ec_u_1) → σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (i : σ) ↦ ec33358_4551_1_277.{ec_u_1} σ i

@[reducible] noncomputable def ec33358_4551_1_286.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_270.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_287.{ec_u_1} :
    (σ : Type ec_u_1) → σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (i : σ) ↦ ec33358_4551_1_281.{ec_u_1} σ i

@[reducible] noncomputable def ec33358_4551_1_288.{ec_u_1} :
    (σ : Type ec_u_1) → List.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (t : List.{ec_u_1} σ) ↦ @Multiset.ofList.{ec_u_1} σ t

@[reducible] noncomputable def ec33358_4551_1_290.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (i : σ) ↦ ec33358_4551_1_275.{ec_u_1} σ h i

@[reducible] noncomputable def ec33358_4551_1_291.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_271.{ec_u_1} σ h t

@[reducible] noncomputable def ec33358_4551_1_292.{ec_u_1} :
    (σ : Type ec_u_1) → List.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_90.{ec_u_1} σ (ec33358_4551_1_288.{ec_u_1} σ t)

@[reducible] noncomputable def ec33358_4551_1_293.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (i : σ) (t : List.{ec_u_1} σ) ↦ @Multiset.cons.{ec_u_1} σ i (ec33358_4551_1_288.{ec_u_1} σ t)

@[reducible] noncomputable def ec33358_4551_1_294.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_225.{ec_u_1} σ h (ec33358_4551_1_288.{ec_u_1} σ t)

@[reducible] noncomputable def ec33358_4551_1_295.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (t : List.{ec_u_1} σ) ↦ motive (ec33358_4551_1_292.{ec_u_1} σ t)

@[reducible] noncomputable def ec33358_4551_1_296 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_279 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec33358_4551_1_297.{ec_u_1} :
    (σ : Type ec_u_1) → List.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_85.{ec_u_1} σ (ec33358_4551_1_292.{ec_u_1} σ t)

@[reducible] noncomputable def ec33358_4551_1_298.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (t : List.{ec_u_1} σ) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec33358_4551_1_295.{ec_u_1} σ motive t)

@[reducible] noncomputable def ec33358_4551_1_299 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_4551_1_296 token token_1 token_2 token_3 token_4 token_5)

@[reducible] noncomputable def ec33358_4551_1_300.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_86.{ec_u_1} σ (ec33358_4551_1_288.{ec_u_1} σ t) (ec33358_4551_1_284.{ec_u_1} σ i)

@[reducible] noncomputable def ec33358_4551_1_301.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (i : σ) (t : List.{ec_u_1} σ) ↦ motive (ec33358_4551_1_90.{ec_u_1} σ (@Multiset.ofList.{ec_u_1} σ (ec33358_4551_1_272.{ec_u_1} σ i t)))

@[reducible] noncomputable def ec33358_4551_1_302.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_90.{ec_u_1} σ (ec33358_4551_1_300.{ec_u_1} σ i t)

@[reducible] noncomputable def ec33358_4551_1_303.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_297.{ec_u_1} σ t (ec33358_4551_1_287.{ec_u_1} σ i)

@[reducible] noncomputable def ec33358_4551_1_304.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (i : σ) (t : List.{ec_u_1} σ) ↦ motive (ec33358_4551_1_297.{ec_u_1} σ t (ec33358_4551_1_285.{ec_u_1} σ i))

@[reducible] noncomputable def ec33358_4551_1_305.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_68.{ec_u_1} σ (ec33358_4551_1_45.{ec_u_1} σ (@Multiset.instAdd.{ec_u_1} σ)) (ec33358_4551_1_284.{ec_u_1} σ i) (ec33358_4551_1_288.{ec_u_1} σ t)

@[reducible] noncomputable def ec33358_4551_1_306.{ec_u_1} :
    (σ : Type ec_u_1) → List.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_297.{ec_u_1} σ t

@[reducible] noncomputable def ec33358_4551_1_307.{ec_u_1} :
    (σ : Type ec_u_1) → σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (i : σ) ↦ ec33358_4551_1_284.{ec_u_1} σ i

@[reducible] noncomputable def ec33358_4551_1_310.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_286.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_311.{ec_u_1} :
    (σ : Type ec_u_1) → List.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_288.{ec_u_1} σ t

@[reducible] noncomputable def ec33358_4551_1_312.{ec_u_1} :
    (σ : Type ec_u_1) → List.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_292.{ec_u_1} σ t

@[reducible] noncomputable def ec33358_4551_1_313.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_294.{ec_u_1} σ h t

@[reducible] noncomputable def ec33358_4551_1_314.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_302.{ec_u_1} σ i t

@[reducible] noncomputable def ec33358_4551_1_315.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_291.{ec_u_1} σ h t

@[reducible] noncomputable def ec33358_4551_1_316.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_298.{ec_u_1} σ motive t

@[reducible] noncomputable def ec33358_4551_1_317.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_293.{ec_u_1} σ i t

@[reducible] noncomputable def ec33358_4551_1_318.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_295.{ec_u_1} σ motive t

@[reducible] noncomputable def ec33358_4551_1_319.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_305.{ec_u_1} σ i t

@[reducible] noncomputable def ec33358_4551_1_320.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (i : σ) ↦ ec33358_4551_1_290.{ec_u_1} σ h i

@[reducible] noncomputable def ec33358_4551_1_321.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_303.{ec_u_1} σ i t

@[reducible] noncomputable def ec33358_4551_1_323.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_301.{ec_u_1} σ motive i t

@[reducible] noncomputable def ec33358_4551_1_324.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_304.{ec_u_1} σ motive i t

@[reducible] noncomputable def ec33358_4551_1_325 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_296 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec33358_4551_1_326 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_299 token token_1 token_2 token_3 token_4 token_5 token_6

@[reducible] noncomputable def ec33358_4551_1_328 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_4551_1_326 token token_1 token_2 token_3 token_4 token_5 token_6)

@[reducible] noncomputable def ec33358_4551_1_330.{ec_u_1} :
    (σ : Type ec_u_1) → List.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_312.{ec_u_1} σ t

@[reducible] noncomputable def ec33358_4551_1_331.{ec_u_1} :
    (σ : Type ec_u_1) → List.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_311.{ec_u_1} σ t

@[reducible] noncomputable def ec33358_4551_1_332.{ec_u_1} :
    (σ : Type ec_u_1) → List.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_306.{ec_u_1} σ t

@[reducible] noncomputable def ec33358_4551_1_334.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_310.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_335.{ec_u_1} :
    (σ : Type ec_u_1) → σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (i : σ) ↦ ec33358_4551_1_307.{ec_u_1} σ i

@[reducible] noncomputable def ec33358_4551_1_336.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (i : σ) ↦ ec33358_4551_1_320.{ec_u_1} σ h i

@[reducible] noncomputable def ec33358_4551_1_337.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_315.{ec_u_1} σ h t

@[reducible] noncomputable def ec33358_4551_1_338.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_314.{ec_u_1} σ i t

@[reducible] noncomputable def ec33358_4551_1_339.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_321.{ec_u_1} σ i t

@[reducible] noncomputable def ec33358_4551_1_340.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_316.{ec_u_1} σ motive t

@[reducible] noncomputable def ec33358_4551_1_341.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_318.{ec_u_1} σ motive t

@[reducible] noncomputable def ec33358_4551_1_342.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_313.{ec_u_1} σ h t

@[reducible] noncomputable def ec33358_4551_1_343.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_319.{ec_u_1} σ i t

@[reducible] noncomputable def ec33358_4551_1_344.{ec_u_1} :
    (σ : Type ec_u_1) → σ → List.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_317.{ec_u_1} σ i t

@[reducible] noncomputable def ec33358_4551_1_346.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_324.{ec_u_1} σ motive i t

@[reducible] noncomputable def ec33358_4551_1_347.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (i : σ) (t : List.{ec_u_1} σ) ↦ ec33358_4551_1_323.{ec_u_1} σ motive i t

@[reducible] noncomputable def ec33358_4551_1_348 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_326 token token_1 token_2 token_3 token_4 token_5 token_6

@[reducible] noncomputable def ec33358_4551_1_350 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 token_7 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_328 token token_1 token_2 token_3 token_4 token_5 token_6 token_7

@[reducible] noncomputable def ec33358_5381_1_0 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec33358_5381_1_1 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec33358_5381_1_2 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_5381_1_0

@[reducible] noncomputable def ec33358_5381_1_3 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_5381_1_2

@[reducible] noncomputable def ec33358_5381_1_4 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_5381_1_3

@[reducible] noncomputable def ec33358_5381_1_5 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_5381_1_4

@[reducible] noncomputable def ec33358_5381_1_6.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (β : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_2 + 1) (ec_u_1 + 1)} (Prod.{ec_u_2, ec_u_1} α β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_2 + 1) (ec_u_1 + 1), ec_u_2} (Prod.{ec_u_2, ec_u_1} α β) (fun (self : Prod.{ec_u_2, ec_u_1} α β) ↦ α) (@OAI.NumberTheory.Transcendence.Effective.repProd.{ec_u_2, ec_u_1} α β inst inst_1) fun (x : Prod.{ec_u_2, ec_u_1} α β) ↦ inst) (@Prod.fst.{ec_u_2, ec_u_1} α β)

@[reducible] noncomputable def ec33358_5381_1_7.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (β : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_2 + 1) (ec_u_1 + 1)} (Prod.{ec_u_2, ec_u_1} α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_2 + 1) (ec_u_1 + 1), ec_u_1} (Prod.{ec_u_2, ec_u_1} α β) (fun (self : Prod.{ec_u_2, ec_u_1} α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd.{ec_u_2, ec_u_1} α β inst inst_1) fun (x : Prod.{ec_u_2, ec_u_1} α β) ↦ inst_1) (@Prod.snd.{ec_u_2, ec_u_1} α β)

@[reducible] noncomputable def ec33358_5381_1_20.{ec_u_1, ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (α : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (List.{max ec_u_1 ec_u_2} α → OAI.NumberTheory.Transcendence.Effective.ETask) fun (A : List.{max ec_u_1 ec_u_2} α → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (A (@List.nil.{max ec_u_1 ec_u_2} α)) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{(max ec_u_1 ec_u_2) + 1} α inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{(max ec_u_1 ec_u_2) + 1} (List.{max ec_u_1 ec_u_2} α) (@OAI.NumberTheory.Transcendence.Effective.repList.{max ec_u_1 ec_u_2} α inst) fun (xs : List.{max ec_u_1 ec_u_2} α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (A xs) (A (@List.cons.{max ec_u_1 ec_u_2} α x xs))) (@OAI.NumberTheory.Transcendence.Effective.eInput.{(max ec_u_1 ec_u_2) + 1} (List.{max ec_u_1 ec_u_2} α) (@OAI.NumberTheory.Transcendence.Effective.repList.{max ec_u_1 ec_u_2} α inst) fun (l : List.{max ec_u_1 ec_u_2} α) ↦ A l))

@[reducible] noncomputable def ec33358_5381_1_21.{ec_u_1, ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_5381_1_20.{ec_u_1, ec_u_2} OAI.NumberTheory.Transcendence.Effective.can_list_induction.{max ec_u_1 ec_u_2}

@[reducible] noncomputable def ec33358_5381_1_23.{ec_u_1, ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec33358_5381_1_21.{ec_u_1, ec_u_2} ec33358_5381_1_3

@[reducible] noncomputable def ec33358_5381_1_24.{ec_u_1, ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (α : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (β : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max ec_u_1 ec_u_2) + 1} ((α → β) → List.{max ec_u_1 ec_u_2} α → List.{max ec_u_1 ec_u_2} β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (α → β) (fun (f : α → β) ↦ List.{max ec_u_1 ec_u_2} α → List.{max ec_u_1 ec_u_2} β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} α (fun (a : α) ↦ β) inst fun (x : α) ↦ inst_1) fun (x : α → β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (List.{max ec_u_1 ec_u_2} α) (fun (l : List.{max ec_u_1 ec_u_2} α) ↦ List.{max ec_u_1 ec_u_2} β) (@OAI.NumberTheory.Transcendence.Effective.repList.{max ec_u_1 ec_u_2} α inst) fun (x : List.{max ec_u_1 ec_u_2} α) ↦ @OAI.NumberTheory.Transcendence.Effective.repList.{max ec_u_1 ec_u_2} β inst_1) (@List.map.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} α β)

@[reducible] noncomputable def ec33358_5381_1_31.{ec_u_1, ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (R : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} R) fun [inst : Semiring.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (M : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (AddCommMonoid.{ec_u_1} M) fun [inst_1 : AddCommMonoid.{ec_u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@Module.{ec_u_1, ec_u_1} R M inst inst_1) fun [inst_3 : @Module.{ec_u_1, ec_u_1} R M inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (S : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} S) fun [inst_4 : Semiring.{ec_u_1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (N : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (AddCommMonoid.{max ec_u_1 ec_u_2} N) fun [inst_5 : AddCommMonoid.{max ec_u_1 ec_u_2} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} N) fun [inst_6 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@Module.{ec_u_1, max ec_u_1 ec_u_2} S N inst_4 inst_5) fun [inst_7 : @Module.{ec_u_1, max ec_u_1 ec_u_2} S N inst_4 inst_5] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) fun (σ : @RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 inst_2 inst_6 σ) fun (f : @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (M → N) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, max ec_u_1 ec_u_2} M (fun (a : M) ↦ N) inst_2 fun (x : M) ↦ inst_6) (@DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) M (fun (x : M) ↦ N) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 σ) f)

@[reducible] noncomputable def ec33358_5381_1_70.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_71.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_5381_1_72.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_5381_1_73.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.monomial.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_74.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_5381_1_75.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OfNat.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (nat_lit 0) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Zero.toOfNat0.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)

@[reducible] noncomputable def ec33358_5381_1_76.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_5381_1_70.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toModule.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_5381_1_77.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → HAdd.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @instHAdd.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)

@[reducible] noncomputable def ec33358_5381_1_78.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.splitOnE.{max (ec_u_1 + 1) (ec_u_2 + 1)} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)

@[reducible] noncomputable def ec33358_5381_1_79.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)

@[reducible] noncomputable def ec33358_5381_1_80.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ @Prod.snd.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R

@[reducible] noncomputable def ec33358_5381_1_81.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ @Prod.fst.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R

@[reducible] noncomputable def ec33358_5381_1_83.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OfNat.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (nat_lit 0) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OfNat.ofNat.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (nat_lit 0)

@[reducible] noncomputable def ec33358_5381_1_84.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ @List.cons.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)

@[reducible] noncomputable def ec33358_5381_1_85.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_5381_1_86.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_5381_1_88.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → HAdd.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @HAdd.hAdd.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)

@[reducible] noncomputable def ec33358_5381_1_89.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)

@[reducible] noncomputable def ec33358_5381_1_92.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) (ec33358_5381_1_70.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_76.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_5381_1_100.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Distrib.toAdd.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@instDistribOfSemiring.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_89.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_5381_1_101.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MulZeroClass.toZero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@instMulZeroClassOfSemiring.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_89.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_5381_1_108.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_83.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_75.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_101.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_5381_1_109.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ motive (ec33358_5381_1_108.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_5381_1_110.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ motive (ec33358_5381_1_83.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_75.{ec_u_1, ec_u_2} R σ h (@MulZeroClass.toZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@instMulZeroClassOfSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_89.{ec_u_1, ec_u_2} R σ h)))))

@[reducible] noncomputable def ec33358_5381_1_111.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_88.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_77.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_100.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_5381_1_112.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_88.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_77.{ec_u_1, ec_u_2} R σ h (@Distrib.toAdd.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@instDistribOfSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_89.{ec_u_1, ec_u_2} R σ h))))

@[reducible] noncomputable def ec33358_5381_1_113.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @List.sum.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_100.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_101.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_5381_1_114.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @List.sum.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_100.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_101.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_5381_1_117.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @DFunLike.coe.{max (ec_u_2 + 1) (ec_u_1 + 1), ec_u_1 + 1, max (ec_u_2 + 1) (ec_u_1 + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_2 ec_u_1} R R R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_85.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_5381_1_118.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_85.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_5381_1_122.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_117.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_73.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_81.{ec_u_1, ec_u_2} R σ t)) (ec33358_5381_1_80.{ec_u_1, ec_u_2} R σ t)

@[reducible] noncomputable def ec33358_5381_1_124.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @List.map.{max ec_u_1 ec_u_2, max ec_u_2 ec_u_1} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_122.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_5381_1_125.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @List.map.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_122.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_5381_1_126.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_124.{ec_u_1, ec_u_2} R σ h (@List.nil.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R))

@[reducible] noncomputable def ec33358_5381_1_127.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_113.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_126.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_5381_1_128.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ motive (ec33358_5381_1_127.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_5381_1_129.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (l : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ motive (ec33358_5381_1_113.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_124.{ec_u_1, ec_u_2} R σ h l))

@[reducible] noncomputable def ec33358_5381_1_133.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_5381_1_70.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_76.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_134.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_74.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_135.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_85.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_136.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_81.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_137.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_70.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_139.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_80.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_140.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_5381_1_71.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_142 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_5381_1_143.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_84.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_144.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_5381_1_79.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_145.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_112.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_146.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_122.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_147.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_113.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_148.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_100.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_149.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_111.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_150.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_125.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_151.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_152.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_114.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_153.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_117.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_154.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_78.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_155.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_73.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_156.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) (ec33358_5381_1_70.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_157.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_108.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_158.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_124.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_159 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_5381_1_142 token)

@[reducible] noncomputable def ec33358_5381_1_160.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_118.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_161.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_101.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_163.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_109.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_164.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_128.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_170.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_110.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_183.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_134.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_184.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_135.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_185.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_136.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_186.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_5381_1_70.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_133.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_188.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_5381_1_140.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_189 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_159 token token_1

@[reducible] noncomputable def ec33358_5381_1_190.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_137.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_192.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_143.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_193.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_139.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_194.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_153.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_195.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_161.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_196.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_148.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_197.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_5381_1_144.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_198.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_152.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_199 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_5381_1_189 token token_1)

@[reducible] noncomputable def ec33358_5381_1_200.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_157.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_201.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) (ec33358_5381_1_70.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_156.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_202.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_158.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_203.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_146.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_204.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_147.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_205.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_151.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_206.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_154.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_207.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_160.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_209.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_150.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_210.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_155.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_211.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_149.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_212.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_145.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_213.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_170.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_215.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_164.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_219.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_163.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_234.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_183.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_235.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_184.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_237.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_192.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_239.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_185.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_240.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_5381_1_188.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_241.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_190.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_242.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_193.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_243.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_5381_1_70.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_186.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_244.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_212.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_245.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_204.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_246.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_211.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_247 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_199 token token_1 token_2

@[reducible] noncomputable def ec33358_5381_1_248.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_5381_1_197.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_249.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_205.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_250.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_200.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_251.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_195.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_252.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_194.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_253.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) (ec33358_5381_1_70.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_201.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_254.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_209.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_256.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_203.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_257.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_202.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_258.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_196.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_259.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_198.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_260.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_207.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_261.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_210.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_263.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_219.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_264.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (p : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ ec33358_5381_1_206.{ec_u_1, ec_u_2} R σ h p

@[reducible] noncomputable def ec33358_5381_1_271.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_215.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_272 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_5381_1_247 token token_1 token_2)

@[reducible] noncomputable def ec33358_5381_1_273.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_213.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_289.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_5381_1_240.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_290.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_234.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_291.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_237.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_292.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_242.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_293.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_5381_1_70.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_243.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_295.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_241.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_296.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_235.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_297.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_239.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_298.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_256.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_299.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_245.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_300.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_244.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_301.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) (ec33358_5381_1_70.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_253.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_302.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_5381_1_248.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_303.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_258.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_304.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_261.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_305.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_249.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_306.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_252.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_307.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_246.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_308.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_254.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_309.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_259.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_310.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_260.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_311.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_251.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_312.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_257.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_313.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_250.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_316.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_273.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_319 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_272 token token_1 token_2 token_3

@[reducible] noncomputable def ec33358_5381_1_320.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_271.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_321.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (p : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ ec33358_5381_1_264.{ec_u_1, ec_u_2} R σ h p

@[reducible] noncomputable def ec33358_5381_1_322.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_263.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_336 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_5381_1_319 token token_1 token_2 token_3)

@[reducible] noncomputable def ec33358_5381_1_346.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_297.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_348.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_5381_1_289.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_350.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_292.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_351.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_296.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_352.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_295.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_353.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_290.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_354.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_291.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_355.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_5381_1_70.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_293.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_356.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_298.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_357.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_304.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_358.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_313.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_359.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_5381_1_302.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_360.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_307.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_362.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_309.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_363.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_303.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_364.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_308.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_365.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_306.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_366.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_305.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_367.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_299.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_368.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_310.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_369.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_300.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_370.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) (ec33358_5381_1_70.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_301.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_371.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_311.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_372.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_312.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_373.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_316.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_377.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_320.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_378 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_319 token token_1 token_2 token_3

@[reducible] noncomputable def ec33358_5381_1_379.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_322.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_381 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_336 token token_1 token_2 token_3

@[reducible] noncomputable def ec33358_5381_1_397.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (l : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_367.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_372.{ec_u_1, ec_u_2} R σ h l)

@[reducible] noncomputable def ec33358_5381_1_398.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (l : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ motive (ec33358_5381_1_397.{ec_u_1, ec_u_2} R σ h l)

@[reducible] noncomputable def ec33358_5381_1_399.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_346.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_400.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_5381_1_348.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_401.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_5381_1_70.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_355.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_402.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_351.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_403.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_353.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_404.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_352.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_405.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_354.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_407.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_350.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_409.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_364.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_410.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_363.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_411.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_362.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_412.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_356.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_413.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_366.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_414.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_358.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_415.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_5381_1_359.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_416.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_357.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_417.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_371.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_418.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_372.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_419.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_369.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_421.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_367.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_422.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_365.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_423.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_360.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_424.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) (ec33358_5381_1_70.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_370.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_425.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_368.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_426.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_373.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_428.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_379.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_429.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_377.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_434.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (l : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_397.{ec_u_1, ec_u_2} R σ h l

@[reducible] noncomputable def ec33358_5381_1_439 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_381 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec33358_5381_1_444.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (l : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_398.{ec_u_1, ec_u_2} R σ h motive l

@[reducible] noncomputable def ec33358_5381_1_450 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_5381_1_439 token token_1 token_2 token_3 token_4)

@[reducible] noncomputable def ec33358_5381_1_457.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_402.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_458.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_5381_1_70.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_401.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_459.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_404.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_460.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_405.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_461.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_407.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_462.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_5381_1_400.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_464.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_403.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_466.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_399.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_467.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_409.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_468.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_414.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_469.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_417.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_470.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_410.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_471.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_411.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_472.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) (ec33358_5381_1_70.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_424.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_473.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_416.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_474.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_423.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_475.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_425.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_476.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_413.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_477.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_5381_1_415.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_478.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_418.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_479.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_421.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_480.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_422.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_482.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_412.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_483.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_419.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_485.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_428.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_486.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_426.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_488.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_5381_1_429.{ec_u_1, ec_u_2} R σ h motive

@[reducible] noncomputable def ec33358_5381_1_492 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_439 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec33358_5381_1_500.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (l : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_444.{ec_u_1, ec_u_2} R σ h motive l

@[reducible] noncomputable def ec33358_5381_1_506 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_450 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec33358_5381_1_513.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_459.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_515.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_461.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_516.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_5381_1_70.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_458.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_517.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_466.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_518.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_457.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_520.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_464.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_521.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_5381_1_462.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_522.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_460.{ec_u_1, ec_u_2} R σ t

@[reducible] noncomputable def ec33358_5381_1_523.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_480.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_524.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_515.{ec_u_1, ec_u_2} R σ t

@[reducible] noncomputable def ec33358_5381_1_525.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_5381_1_477.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_526.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_476.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_527.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_482.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_528.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_469.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_529.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_479.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_530.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_474.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_531.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_478.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_532.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_473.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_533.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_467.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_534.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_470.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_535.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_517.{ec_u_1, ec_u_2} R σ t

@[reducible] noncomputable def ec33358_5381_1_536.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_70.{ec_u_1} R h) (ec33358_5381_1_85.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_74.{ec_u_1} R h) (ec33358_5381_1_86.{ec_u_1, ec_u_2} R σ h) (ec33358_5381_1_76.{ec_u_1} R h) (ec33358_5381_1_92.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_475.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_537.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_471.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_538.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) (ec33358_5381_1_70.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_472.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_549 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_506 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec33358_5381_1_554 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_492 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec33358_5381_1_557.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_521.{ec_u_1} R h (ec33358_5381_1_524.{ec_u_1, ec_u_2} R σ t)

@[reducible] noncomputable def ec33358_5381_1_560.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_532.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_535.{ec_u_1, ec_u_2} R σ t)

@[reducible] noncomputable def ec33358_5381_1_561.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_523.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_560.{ec_u_1, ec_u_2} R σ h t)

@[reducible] noncomputable def ec33358_5381_1_562.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_536.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_560.{ec_u_1, ec_u_2} R σ h t)

@[reducible] noncomputable def ec33358_5381_1_563.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_561.{ec_u_1, ec_u_2} R σ h t (ec33358_5381_1_524.{ec_u_1, ec_u_2} R σ t)

@[reducible] noncomputable def ec33358_5381_1_564.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ motive (ec33358_5381_1_563.{ec_u_1, ec_u_2} R σ h t)

@[reducible] noncomputable def ec33358_5381_1_565.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec33358_5381_1_564.{ec_u_1, ec_u_2} R σ h motive t)

@[reducible] noncomputable def ec33358_5381_1_566.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_483.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_563.{ec_u_1, ec_u_2} R σ h t)

@[reducible] noncomputable def ec33358_5381_1_567.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_531.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_568.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_529.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_569.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_517.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_570.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_520.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_571.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_5381_1_70.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_516.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_573.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_518.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_574.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_515.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_575.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_513.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_576.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_524.{ec_u_1, ec_u_2} R σ t

@[reducible] noncomputable def ec33358_5381_1_577.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_528.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_578.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_530.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_579.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_535.{ec_u_1, ec_u_2} R σ t

@[reducible] noncomputable def ec33358_5381_1_580.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_527.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_581.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_537.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_582.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_529.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_583.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_531.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_584.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_532.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_585.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_526.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_586.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_533.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_587.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_5381_1_525.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_588.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) (ec33358_5381_1_70.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_538.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_589.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_534.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_590.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_562.{ec_u_1, ec_u_2} R σ h t

@[reducible] noncomputable def ec33358_5381_1_592.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_586.{ec_u_1, ec_u_2} R σ h ts

@[reducible] noncomputable def ec33358_5381_1_595.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_563.{ec_u_1, ec_u_2} R σ h t

@[reducible] noncomputable def ec33358_5381_1_597.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_522.{ec_u_1, ec_u_2} R σ t ts

@[reducible] noncomputable def ec33358_5381_1_598.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_560.{ec_u_1, ec_u_2} R σ h t

@[reducible] noncomputable def ec33358_5381_1_599.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_566.{ec_u_1, ec_u_2} R σ h t

@[reducible] noncomputable def ec33358_5381_1_600.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_557.{ec_u_1, ec_u_2} R σ h t

@[reducible] noncomputable def ec33358_5381_1_601.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_565.{ec_u_1, ec_u_2} R σ h motive t

@[reducible] noncomputable def ec33358_5381_1_602.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_564.{ec_u_1, ec_u_2} R σ h motive t

@[reducible] noncomputable def ec33358_5381_1_614 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_549 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec33358_5381_1_617 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_5381_1_614 token token_1 token_2 token_3 token_4 token_5)

@[reducible] noncomputable def ec33358_5381_1_619.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_581.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_592.{ec_u_1, ec_u_2} R σ h ts)

@[reducible] noncomputable def ec33358_5381_1_620.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ motive (ec33358_5381_1_582.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_583.{ec_u_1, ec_u_2} R σ h ts))

@[reducible] noncomputable def ec33358_5381_1_621.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ motive (ec33358_5381_1_619.{ec_u_1, ec_u_2} R σ h ts)

@[reducible] noncomputable def ec33358_5381_1_622.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ motive (ec33358_5381_1_582.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_583.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_597.{ec_u_1, ec_u_2} R σ t ts)))

@[reducible] noncomputable def ec33358_5381_1_623.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ @List.cons.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_5381_1_595.{ec_u_1, ec_u_2} R σ h t) (ec33358_5381_1_592.{ec_u_1, ec_u_2} R σ h ts)

@[reducible] noncomputable def ec33358_5381_1_624.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ motive (ec33358_5381_1_599.{ec_u_1, ec_u_2} R σ h t (ec33358_5381_1_619.{ec_u_1, ec_u_2} R σ h ts))

@[reducible] noncomputable def ec33358_5381_1_626.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_578.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_595.{ec_u_1, ec_u_2} R σ h t) (ec33358_5381_1_619.{ec_u_1, ec_u_2} R σ h ts)

@[reducible] noncomputable def ec33358_5381_1_627.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ motive (ec33358_5381_1_626.{ec_u_1, ec_u_2} R σ h t ts)

@[reducible] noncomputable def ec33358_5381_1_628.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec33358_5381_1_621.{ec_u_1, ec_u_2} R σ h motive ts) (ec33358_5381_1_624.{ec_u_1, ec_u_2} R σ h motive t ts)

@[reducible] noncomputable def ec33358_5381_1_630.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_569.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_631.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_5381_1_70.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_571.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_632.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_573.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_633.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_575.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_634.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_570.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_635.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_574.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_636.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) (ec33358_5381_1_70.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_588.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_637.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_586.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_638.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_579.{ec_u_1, ec_u_2} R σ t

@[reducible] noncomputable def ec33358_5381_1_639.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_581.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_640.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_577.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_641.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_576.{ec_u_1, ec_u_2} R σ t

@[reducible] noncomputable def ec33358_5381_1_642.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_589.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_643.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_585.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_644.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_580.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_645.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_582.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_646.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_5381_1_587.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_647.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_584.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_652.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_619.{ec_u_1, ec_u_2} R σ h ts

@[reducible] noncomputable def ec33358_5381_1_653.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_600.{ec_u_1, ec_u_2} R σ h t

@[reducible] noncomputable def ec33358_5381_1_654.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_595.{ec_u_1, ec_u_2} R σ h t

@[reducible] noncomputable def ec33358_5381_1_655.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_598.{ec_u_1, ec_u_2} R σ h t

@[reducible] noncomputable def ec33358_5381_1_656.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_590.{ec_u_1, ec_u_2} R σ h t

@[reducible] noncomputable def ec33358_5381_1_657.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_592.{ec_u_1, ec_u_2} R σ h ts

@[reducible] noncomputable def ec33358_5381_1_663.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_623.{ec_u_1, ec_u_2} R σ h t ts

@[reducible] noncomputable def ec33358_5381_1_664.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_620.{ec_u_1, ec_u_2} R σ h motive ts

@[reducible] noncomputable def ec33358_5381_1_670.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_602.{ec_u_1, ec_u_2} R σ h motive t

@[reducible] noncomputable def ec33358_5381_1_672.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_601.{ec_u_1, ec_u_2} R σ h motive t

@[reducible] noncomputable def ec33358_5381_1_673.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_628.{ec_u_1, ec_u_2} R σ h motive t ts

@[reducible] noncomputable def ec33358_5381_1_674.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_627.{ec_u_1, ec_u_2} R σ h motive t ts

@[reducible] noncomputable def ec33358_5381_1_675.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_622.{ec_u_1, ec_u_2} R σ h motive t ts

@[reducible] noncomputable def ec33358_5381_1_680 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_614 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec33358_5381_1_681 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_617 token token_1 token_2 token_3 token_4 token_5 token_6

@[reducible] noncomputable def ec33358_5381_1_682 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_5381_1_681 token token_1 token_2 token_3 token_4 token_5 token_6)

@[reducible] noncomputable def ec33358_5381_1_684.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_635.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_686.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_633.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_687.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ ec33358_5381_1_630.{ec_u_1, ec_u_2} R σ

@[reducible] noncomputable def ec33358_5381_1_688.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_632.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_689.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_634.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_690.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_5381_1_70.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_631.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_691.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_638.{ec_u_1, ec_u_2} R σ t

@[reducible] noncomputable def ec33358_5381_1_692.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_645.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_693.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_5381_1_646.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_694.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_643.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_695.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_647.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_696.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_644.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_697.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) (ec33358_5381_1_70.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) (ec33358_5381_1_70.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_636.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_698.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_641.{ec_u_1, ec_u_2} R σ t

@[reducible] noncomputable def ec33358_5381_1_699.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_642.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_700.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_639.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_701.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_640.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_702.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_637.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_5381_1_703.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_652.{ec_u_1, ec_u_2} R σ h ts

@[reducible] noncomputable def ec33358_5381_1_705.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_655.{ec_u_1, ec_u_2} R σ h t

@[reducible] noncomputable def ec33358_5381_1_707.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_654.{ec_u_1, ec_u_2} R σ h t

@[reducible] noncomputable def ec33358_5381_1_709.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_656.{ec_u_1, ec_u_2} R σ h t

@[reducible] noncomputable def ec33358_5381_1_711.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_657.{ec_u_1, ec_u_2} R σ h ts

@[reducible] noncomputable def ec33358_5381_1_712.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_653.{ec_u_1, ec_u_2} R σ h t

@[reducible] noncomputable def ec33358_5381_1_718.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_663.{ec_u_1, ec_u_2} R σ h t ts

@[reducible] noncomputable def ec33358_5381_1_721.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_672.{ec_u_1, ec_u_2} R σ h motive t

@[reducible] noncomputable def ec33358_5381_1_722.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_670.{ec_u_1, ec_u_2} R σ h motive t

@[reducible] noncomputable def ec33358_5381_1_728.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_673.{ec_u_1, ec_u_2} R σ h motive t ts

@[reducible] noncomputable def ec33358_5381_1_730.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_674.{ec_u_1, ec_u_2} R σ h motive t ts

@[reducible] noncomputable def ec33358_5381_1_732.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) (ts : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R)) ↦ ec33358_5381_1_675.{ec_u_1, ec_u_2} R σ h motive t ts

@[reducible] noncomputable def ec33358_5381_1_734 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_681 token token_1 token_2 token_3 token_4 token_5 token_6

@[reducible] noncomputable def ec33358_5381_1_736 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 token_7 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_682 token token_1 token_2 token_3 token_4 token_5 token_6 token_7

@[reducible] noncomputable def ec33358_5381_1_739 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 token_7 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_5381_1_736 token token_1 token_2 token_3 token_4 token_5 token_6 token_7)

@[reducible] noncomputable def ec33358_5381_1_745.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_686.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_747.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (x : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_684.{ec_u_1, ec_u_2} R σ x

@[reducible] noncomputable def ec33358_5381_1_748.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (x : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_687.{ec_u_1, ec_u_2} R σ x

@[reducible] noncomputable def ec33358_5381_1_753.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (x : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_521.{ec_u_1} R h (ec33358_5381_1_747.{ec_u_1, ec_u_2} R σ x)

@[reducible] noncomputable def ec33358_5381_1_754.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (x : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_695.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_748.{ec_u_1, ec_u_2} R σ x)

@[reducible] noncomputable def ec33358_5381_1_755 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 token_7 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_739 token token_1 token_2 token_3 token_4 token_5 token_6 token_7

@[reducible] noncomputable def ec33358_5381_1_756.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (x : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_536.{ec_u_1, ec_u_2} R σ h (ec33358_5381_1_754.{ec_u_1, ec_u_2} R σ h x)

@[reducible] noncomputable def ec33358_5381_1_757.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_5381_1_745.{ec_u_1} R h

@[reducible] noncomputable def ec33358_5381_1_759.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (x : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_747.{ec_u_1, ec_u_2} R σ x

@[reducible] noncomputable def ec33358_5381_1_761.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (x : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_753.{ec_u_1, ec_u_2} R σ h x

@[reducible] noncomputable def ec33358_5381_1_762.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (x : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_756.{ec_u_1, ec_u_2} R σ h x

@[reducible] noncomputable def ec33358_5381_1_763.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (x : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_5381_1_1) R) ↦ ec33358_5381_1_754.{ec_u_1, ec_u_2} R σ h x

@[reducible] noncomputable def ec33358_5381_1_765 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 token_7 token_8 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_5381_1_755 token token_1 token_2 token_3 token_4 token_5 token_6 token_7 token_8

@[reducible] noncomputable def ec33358_6113_1_0 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec33358_6113_1_1 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_6113_1_2 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec33358_6113_1_3 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_6113_1_0

@[reducible] noncomputable def ec33358_6113_1_4 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_6113_1_3

@[reducible] noncomputable def ec33358_6113_1_5 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec33358_6113_1_6 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_6113_1_4

@[reducible] noncomputable def ec33358_6113_1_7 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec33358_6113_1_4 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec33358_6113_1_11.{ec_u_1, ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (R : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} R) fun [inst : Semiring.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (M : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (AddCommMonoid.{ec_u_1} M) fun [inst_1 : AddCommMonoid.{ec_u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@Module.{ec_u_1, ec_u_1} R M inst inst_1) fun [inst_3 : @Module.{ec_u_1, ec_u_1} R M inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (S : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} S) fun [inst_4 : Semiring.{ec_u_1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (N : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (AddCommMonoid.{max ec_u_1 ec_u_2} N) fun [inst_5 : AddCommMonoid.{max ec_u_1 ec_u_2} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} N) fun [inst_6 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@Module.{ec_u_1, max ec_u_1 ec_u_2} S N inst_4 inst_5) fun [inst_7 : @Module.{ec_u_1, max ec_u_1 ec_u_2} S N inst_4 inst_5] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) fun (σ : @RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 inst_2 inst_6 σ) fun (f : @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (M → N) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, max ec_u_1 ec_u_2} M (fun (a : M) ↦ N) inst_2 fun (x : M) ↦ inst_6) (@DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) M (fun (x : M) ↦ N) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 σ) f)

@[reducible] noncomputable def ec33358_6113_1_38.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_39.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_6113_1_40.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_2 + 1} σ h

@[reducible] noncomputable def ec33358_6113_1_41.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_6113_1_42.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} σ h

@[reducible] noncomputable def ec33358_6113_1_43.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.monomial.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_44.{ec_u_2} :
    (σ : Type ec_u_2) → Add.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat ec33358_6113_1_1))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAdd.{ec_u_2, 0} σ Nat ec33358_6113_1_1

@[reducible] noncomputable def ec33358_6113_1_45.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.X.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_6113_1_46.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → NonAssocSemiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_6113_1_47.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_6113_1_48.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_6113_1_38.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toModule.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_6113_1_51.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_46.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @RingHom.id.{ec_u_1} R (ec33358_6113_1_46.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_6113_1_52.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_6113_1_55.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)

@[reducible] noncomputable def ec33358_6113_1_56.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.nonAssocSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h) (@Finsupp.instAddZeroClass.{ec_u_2, 0} σ Nat ec33358_6113_1_1)

@[reducible] noncomputable def ec33358_6113_1_58.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) (ec33358_6113_1_38.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_48.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_6113_1_61.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @HMul.hMul.{max ec_u_1 ec_u_2, max ec_u_2 ec_u_1, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@instHMul.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@AddMonoidAlgebra.instMul.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_6113_1_2) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_44.{ec_u_2} σ)))

@[reducible] noncomputable def ec33358_6113_1_62.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ motive (@OfNat.ofNat.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (nat_lit 0) (@Zero.toOfNat0.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MulZeroClass.toZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@instMulZeroClassOfSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_55.{ec_u_1, ec_u_2} R σ h)))))

@[reducible] noncomputable def ec33358_6113_1_63.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @DFunLike.coe.{max (ec_u_2 + 1) (ec_u_1 + 1), ec_u_1 + 1, max (ec_u_2 + 1) (ec_u_1 + 1)} (@RingHom.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_56.{ec_u_1, ec_u_2} R σ h)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@RingHom.instFunLike.{ec_u_1, max ec_u_2 ec_u_1} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_46.{ec_u_1} R h) (ec33358_6113_1_56.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.C.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_6113_1_64.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (motive : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_6113_1_39.{ec_u_1} R h_1 fun (r : R) ↦ motive (ec33358_6113_1_63.{ec_u_1, ec_u_2} R σ h r)

@[reducible] noncomputable def ec33358_6113_1_70.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_51.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_47.{ec_u_1} R h) (ec33358_6113_1_52.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_48.{ec_u_1} R h) (ec33358_6113_1_58.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @DFunLike.coe.{max (ec_u_2 + 1) (ec_u_1 + 1), ec_u_1 + 1, max (ec_u_2 + 1) (ec_u_1 + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_51.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_47.{ec_u_1} R h) (ec33358_6113_1_52.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_48.{ec_u_1} R h) (ec33358_6113_1_58.{ec_u_1, ec_u_2} R σ h)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_2 ec_u_1} R R R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_38.{ec_u_1} R h) (ec33358_6113_1_47.{ec_u_1} R h) (ec33358_6113_1_52.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_48.{ec_u_1} R h) (ec33358_6113_1_58.{ec_u_1, ec_u_2} R σ h) (ec33358_6113_1_51.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_6113_1_74.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_6113_1_38.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_6113_1_38.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_6113_1_48.{ec_u_1} R h

@[reducible] noncomputable def ec33358_6113_1_76.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_6113_1_42.{ec_u_2} σ h

universe u_3

universe u_4

end OAI.NumberTheory.Transcendence.Effective.Mv
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_HeightReading_Transfer
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Unpack a successful reading into two tests, by transfer. -/
def unpack : Event fun M : ManySortedModel C =>
    ∀ (r s : M.ty (.quote Recipe)) (β : M.ty F) (xs : M.ty F.list) (h : M.R),
      M.heightReading (M.pair r s) β xs h →
      ∃ p n, Test M r β xs p ∧ Test M s β xs n ∧ h = p - n := by
  exact (by rename_i ec_h0 ec_h1; exact (ec31920_1790_1_173 C F ec_h0 ec_h1 fun (x : C) (x_1 x_2 : OAI.NumberTheory.EffectiveVojta.Recipe) (x_3 : @OAI.NumberTheory.EffectiveVojta.Fam.ty C F x) (x_4 : List (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F x)) (x_5 : Real) (hp : @OAI.NumberTheory.EffectiveVojta.HeightReading (@OAI.NumberTheory.EffectiveVojta.Fam.ty C F x) (ec_h0 x) (ec_h1 x) (@Prod.mk OAI.NumberTheory.EffectiveVojta.Recipe OAI.NumberTheory.EffectiveVojta.Recipe x_1 x_2) x_3 x_4 x_5) ↦ hp))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_21.{ec_u} :
    ∀ (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M} {motive : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M → Prop}, motive a → ∀ {b : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) a b → motive b :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @Eq.ndrec.{0, 1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_25 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {p : Fin (ec31920_2212_1_19 Y G) → Prop} {motive : @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p → Prop} (t : @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p), (∀ (w : Fin (ec31920_2212_1_19 Y G)) (h : p w), motive (@Exists.intro.{1} (Fin (ec31920_2212_1_19 Y G)) p w h)) → motive t :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @Exists.casesOn.{1} (Fin (ec31920_2212_1_19 Y G))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_27 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {p : Fin (ec31920_2212_1_19 Y G) → Prop} (w : Fin (ec31920_2212_1_19 Y G)), p w → @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @Exists.intro.{1} (Fin (ec31920_2212_1_19 Y G))

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_37.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {f : Fin (ec31920_2212_1_19 Y G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) f) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (f i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @List.mem_ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_58.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1)))), @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Units.val.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))) u) (@OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroOneClass.toMulZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ @Units.ne_zero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1)) (ec31920_2212_1_50.{ec_u} C F ec_h0 ec_h1 M inst_1)

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_64 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {p : Fin (ec31920_2212_1_19 Y G) → Prop} (w : Fin (ec31920_2212_1_19 Y G)), p w → @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_27 Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_65 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {p : Fin (ec31920_2212_1_19 Y G) → Prop} {motive : @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p → Prop} (t : @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p), (∀ (w : Fin (ec31920_2212_1_19 Y G)) (h : p w), motive (@Exists.intro.{1} (Fin (ec31920_2212_1_19 Y G)) p w h)) → motive t :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_25 Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_66.{ec_u} :
    ∀ (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M} {motive : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M → Prop}, motive a → ∀ {b : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) a b → motive b :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec31920_2212_1_21.{ec_u} C M

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_74.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {f : Fin (ec31920_2212_1_19 Y G) → @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F} {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F}, Iff (@Membership.mem.{0, 0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (List.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.instMembership.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F)) (@List.ofFn.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_19 Y G) f) a) (@Exists.{1} (Fin (ec31920_2212_1_19 Y G)) fun (i : Fin (ec31920_2212_1_19 Y G)) ↦ @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (f i) a) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_37.{ec_u} C F M Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_79.{ec_u} :
    ∀ (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) (u : @Units.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1)))), @Ne.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Units.val.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMonoid.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))) u) (@OfNat.ofNat.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (nat_lit 0) (@Zero.toOfNat0.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroClass.toZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MulZeroOneClass.toMulZeroClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@MonoidWithZero.toMulZeroOneClass.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (@Semiring.toMonoidWithZero.{0} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.ty.{ec_u} C M F) (ec31920_2212_1_53.{ec_u} C F ec_h0 ec_h1 M inst inst_1))))))) :=
  fun (C : Type ec_u) (F : OAI.NumberTheory.EffectiveVojta.Fam.{ec_u} C) (ec_h0 : (c : C) → Field.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c)) (ec_h1 : ∀ (c : C), @NumberField.{0} (@OAI.NumberTheory.EffectiveVojta.Fam.ty.{ec_u} C F c) (ec_h0 c)) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) (inst : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.Basic.{ec_u} C M) (inst_1 : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberFieldTheory.{ec_u} C M F ec_h0 ec_h1) ↦ ec31920_2212_1_58.{ec_u} C F ec_h0 ec_h1 M inst inst_1

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_87 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {p : Fin (ec31920_2212_1_19 Y G) → Prop} (w : Fin (ec31920_2212_1_19 Y G)), p w → @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_64 Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_88 :
    ∀ (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) {p : Fin (ec31920_2212_1_19 Y G) → Prop} {motive : @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p → Prop} (t : @Exists.{1} (Fin (ec31920_2212_1_19 Y G)) p), (∀ (w : Fin (ec31920_2212_1_19 Y G)) (h : p w), motive (@Exists.intro.{1} (Fin (ec31920_2212_1_19 Y G)) p w h)) → motive t :=
  fun (Y : AlgebraicGeometry.Scheme.{0}) (G : OAI.NumberTheory.EffectiveVojta.Generator Y) ↦ @ec31920_2212_1_65 Y G

omit [∀ c, Field (F c)] [∀ c, NumberField (F c)] in
theorem ec31920_2212_1_91.{ec_u} :
    ∀ (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) {a : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M} {motive : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M → Prop}, motive a → ∀ {b : @OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M}, @Eq.{1} (@OAI.NumberTheory.EffectiveVojta.ManySortedModel.R.{ec_u} C M) a b → motive b :=
  fun (C : Type ec_u) (M : OAI.NumberTheory.EffectiveVojta.ManySortedModel.{ec_u} C) ↦ @ec31920_2212_1_66.{ec_u} C M

end OAI.NumberTheory.EffectiveVojta.HeightReading
end
end
end


