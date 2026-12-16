-- Prove2me | Definitions.hex_8c.hex_01.Def_OAIQ844VE345
-- name    : OAIQ844VE345
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:58:36.93343+00:00
-- url     : https://prove2.me/theorems/8c010449-3dea-5815-ad1c-8c297a684139
-- title:
--   Definitions bundle OAIQ844VE345 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 726 declarations of OpenAI's Lean: 726 definitions. The definitions and types are `OAI.NumberTheory.EffectiveVojta.HeightReading.Test`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_2045`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_0`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_10`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_102`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_107`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_108`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_109`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_115`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_116`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_118`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_119`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_12`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_120`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_13`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_14`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_15`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_16`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_17`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_18`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_19`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_20`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_22`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_23`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_24`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_25`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_26`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_28`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_29`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_30`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_33`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_36`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_37`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_41`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_42`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_45`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_47`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_48`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_49`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_3464_1_50` and 686 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_HeightReading_Transfer`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HeightReading/Transfer.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`Transcendence_Eff_MvPolynomial`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/MvPolynomial.lean), [`Transcendence_Eff_Polynomial`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/Polynomial.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE331`, `OAIQ844VE332` and `OAIQ844VE336` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE358`, `OAIQ844VE360` and `OAIQ844VE361`.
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
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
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
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Sym.Card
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
import Mathlib.Order.Filter.Basic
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
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Flat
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
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_bc.hex_10.Def_OAIQ844VE331
import Definitions.hex_f0.hex_8a.Def_OAIQ844VE332
import Definitions.hex_9b.hex_55.Def_OAIQ844VE336

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Polynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Effective polynomials

* Basic operations, degrees, coefficients, evaluation, differentiation.
* Compute from monomials: `can_liftAdd`, `can_induction`. Or use
  `eff_destruct!`: one case, sum of monomials in a list.
* Dense induction: `can_horner`.
* `can_bound`: find an upper bound on degree.
* Many operations also work with just semidecidable equality on coefficients;
  in particular this condition propagates to polynomials, and even monicity
  is semidecidable.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Poly

open Polynomial

@[reducible] noncomputable def ec68089_5993_1_374.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → {β : @Polynomial.{u_1} R h → Type u_1} → [OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@Polynomial.{u_1} R h)] → [(x : @Polynomial.{u_1} R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (β x)] → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} ((x : @Polynomial.{u_1} R h) → β x) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @ec68089_5993_1_316.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_375.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Zero.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_315.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_376.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → List.{u_1} (@Polynomial.{u_1} R h) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_329.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_377.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → AddCommMonoid.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_322.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_378.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Module.{u_1, u_1} R R h (@Semiring.toAddCommMonoid.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_326.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_379.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_366.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_381.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_1 (ec68089_5993_1_359.{u_1} R t)

@[reducible] noncomputable def ec68089_5993_1_388 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_5993_1_341 token token_1 token_2 token_3

@[reducible] noncomputable def ec68089_5993_1_389 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_5993_1_347 token token_1 token_2 token_3

@[reducible] noncomputable def ec68089_5993_1_390.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_5993_1_351.{u_1} R h h_1 motive

@[reducible] noncomputable def ec68089_5993_1_391.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_367.{u_1} R h (ec68089_5993_1_362.{u_1} R t)

@[reducible] noncomputable def ec68089_5993_1_392.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → @LinearMap.{u_1, u_1, u_1, u_1} R R h h (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R h)) R (@Polynomial.{u_1} R h) (@Semiring.toAddCommMonoid.{u_1} R h) (@Semiring.toAddCommMonoid.{u_1} (@Polynomial.{u_1} R h) (@Polynomial.semiring.{u_1} R h)) (@Semiring.toModule.{u_1} R h) (@Polynomial.module.{u_1, u_1} R h R h (@Semiring.toModule.{u_1} R h)) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_368.{u_1} R h (ec68089_5993_1_359.{u_1} R t)

@[reducible] noncomputable def ec68089_5993_1_393.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → (a : R) → ec68089_5993_1_81.{u_1} R h a :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_365.{u_1} R h (ec68089_5993_1_392.{u_1} R h t)

@[reducible] noncomputable def ec68089_5993_1_395.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (t : Prod.{0, u_1} Nat R) → ec68089_5993_1_81.{u_1} R h (ec68089_5993_1_362.{u_1} R t) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_393.{u_1} R h t (ec68089_5993_1_362.{u_1} R t)

@[reducible] noncomputable def ec68089_5993_1_396.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) ↦ motive (ec68089_5993_1_395.{u_1} R h t)

@[reducible] noncomputable def ec68089_5993_1_397.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec68089_5993_1_396.{u_1} R h motive t)

@[reducible] noncomputable def ec68089_5993_1_398.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_373.{u_1} R h (ec68089_5993_1_395.{u_1} R h t)

@[reducible] noncomputable def ec68089_5993_1_400.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → List.{u_1} (Prod.{0, u_1} Nat R) → List.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_369.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_401.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → List.{u_1} (@Polynomial.{u_1} R h) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_376.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_402.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @RingHom.{u_1, u_1} R R (@Semiring.toNonAssocSemiring.{u_1} R h) (@Semiring.toNonAssocSemiring.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_363.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_403.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → List.{u_1} (@Polynomial.{u_1} R h) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_376.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_404.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (t : Prod.{0, u_1} Nat R) → ec68089_5993_1_81.{u_1} R h (ec68089_5993_1_71.{u_1} R t) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_364.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_405.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_381.{u_1} R t

@[reducible] noncomputable def ec68089_5993_1_406.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_361.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_407.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Module.{u_1, u_1} R (@Polynomial.{u_1} R h) h (@Semiring.toAddCommMonoid.{u_1} (@Polynomial.{u_1} R h) (@Polynomial.semiring.{u_1} R h)) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_358.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_408.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @LinearMap.{u_1, u_1, u_1, u_1} R R h h (ec68089_5993_1_83.{u_1} R h) R (@Polynomial.{u_1} R h) (ec68089_5993_1_69.{u_1} R h) (ec68089_5993_1_85.{u_1} R h) (ec68089_5993_1_70.{u_1} R h) (ec68089_5993_1_89.{u_1} R h) → (a : R) → ec68089_5993_1_81.{u_1} R h a :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_365.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_409.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → R :=
  fun (R : Type u_1) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_362.{u_1} R t

@[reducible] noncomputable def ec68089_5993_1_410.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → Nat :=
  fun (R : Type u_1) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_359.{u_1} R t

@[reducible] noncomputable def ec68089_5993_1_411.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → {β : @Polynomial.{u_1} R h → Type u_1} → [OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@Polynomial.{u_1} R h)] → [(x : @Polynomial.{u_1} R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (β x)] → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} ((x : @Polynomial.{u_1} R h) → β x) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @ec68089_5993_1_374.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_412.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → AddCommMonoid.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_377.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_413.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_5993_1_366.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_414.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Nat → @LinearMap.{u_1, u_1, u_1, u_1} R R h h (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R h)) R (@Polynomial.{u_1} R h) (@Semiring.toAddCommMonoid.{u_1} R h) (@Semiring.toAddCommMonoid.{u_1} (@Polynomial.{u_1} R h) (@Polynomial.semiring.{u_1} R h)) (@Semiring.toModule.{u_1} R h) (@Polynomial.module.{u_1, u_1} R h R h (@Semiring.toModule.{u_1} R h)) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_368.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_415.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → List.{u_1} (Prod.{0, u_1} Nat R) → List.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_369.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_416.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Add.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_371.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_417.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (Prod.{0, u_1} Nat R) :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_5993_1_372.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_418.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Module.{u_1, u_1} R R h (@Semiring.toAddCommMonoid.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_378.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_419.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Zero.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_375.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_423.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → List.{u_1} (Prod.{0, u_1} Nat R) → List.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_415.{u_1} R h ts

@[reducible] noncomputable def ec68089_5993_1_424.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (t : Prod.{0, u_1} Nat R) → ec68089_5993_1_81.{u_1} R h (ec68089_5993_1_362.{u_1} R t) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_395.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_425.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_398.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_426.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_379.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_428.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → (a : R) → ec68089_5993_1_81.{u_1} R h a :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_393.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_429.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_360.{u_1} R h ts

@[reducible] noncomputable def ec68089_5993_1_430.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_391.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_432.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_396.{u_1} R h motive t

@[reducible] noncomputable def ec68089_5993_1_433.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_397.{u_1} R h motive t

@[reducible] noncomputable def ec68089_5993_1_434.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_5993_1_390.{u_1} R h h_1 motive

@[reducible] noncomputable def ec68089_5993_1_438 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_5993_1_389 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec68089_5993_1_439.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → List.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_415.{u_1} R h (ec68089_5993_1_370.{u_1} R t ts)

@[reducible] noncomputable def ec68089_5993_1_441.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → List.{u_1} (Prod.{0, u_1} Nat R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_403.{u_1} R h (ec68089_5993_1_423.{u_1} R h ts)

@[reducible] noncomputable def ec68089_5993_1_442 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec68089_5993_1_438 token token_1 token_2 token_3 token_4)

@[reducible] noncomputable def ec68089_5993_1_443.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ motive (ec68089_5993_1_441.{u_1} R h ts)

@[reducible] noncomputable def ec68089_5993_1_444.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec68089_5993_1_443.{u_1} R h motive ts)

@[reducible] noncomputable def ec68089_5993_1_445.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_425.{u_1} R h t (ec68089_5993_1_441.{u_1} R h ts)

@[reducible] noncomputable def ec68089_5993_1_447.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ motive (ec68089_5993_1_403.{u_1} R h (ec68089_5993_1_439.{u_1} R h t ts))

@[reducible] noncomputable def ec68089_5993_1_448.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ motive (ec68089_5993_1_445.{u_1} R h t ts)

@[reducible] noncomputable def ec68089_5993_1_449.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → List.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ @List.cons.{u_1} (@Polynomial.{u_1} R h) (ec68089_5993_1_424.{u_1} R h t) (ec68089_5993_1_423.{u_1} R h ts)

@[reducible] noncomputable def ec68089_5993_1_451.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_403.{u_1} R h (ec68089_5993_1_449.{u_1} R h t ts)

@[reducible] noncomputable def ec68089_5993_1_452.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_444.{u_1} R h motive ts (ec68089_5993_1_448.{u_1} R h motive t ts)

@[reducible] noncomputable def ec68089_5993_1_453.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Nat → @LinearMap.{u_1, u_1, u_1, u_1} R R h h (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R h)) R (@Polynomial.{u_1} R h) (@Semiring.toAddCommMonoid.{u_1} R h) (@Semiring.toAddCommMonoid.{u_1} (@Polynomial.{u_1} R h) (@Polynomial.semiring.{u_1} R h)) (@Semiring.toModule.{u_1} R h) (@Polynomial.module.{u_1, u_1} R h R h (@Semiring.toModule.{u_1} R h)) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_414.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_454.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Module.{u_1, u_1} R R h (@Semiring.toAddCommMonoid.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_418.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_455.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → R :=
  fun (R : Type u_1) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_409.{u_1} R t

@[reducible] noncomputable def ec68089_5993_1_456.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_5993_1_413.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_457.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Zero.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_419.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_458.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → {β : @Polynomial.{u_1} R h → Type u_1} → [OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@Polynomial.{u_1} R h)] → [(x : @Polynomial.{u_1} R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (β x)] → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} ((x : @Polynomial.{u_1} R h) → β x) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @ec68089_5993_1_411.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_459.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_406.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_460.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (t : Prod.{0, u_1} Nat R) → ec68089_5993_1_81.{u_1} R h (ec68089_5993_1_71.{u_1} R t) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_404.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_461.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → Nat :=
  fun (R : Type u_1) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_410.{u_1} R t

@[reducible] noncomputable def ec68089_5993_1_462.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @LinearMap.{u_1, u_1, u_1, u_1} R R h h (ec68089_5993_1_83.{u_1} R h) R (@Polynomial.{u_1} R h) (ec68089_5993_1_69.{u_1} R h) (ec68089_5993_1_85.{u_1} R h) (ec68089_5993_1_70.{u_1} R h) (ec68089_5993_1_89.{u_1} R h) → (a : R) → ec68089_5993_1_81.{u_1} R h a :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_408.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_463.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Module.{u_1, u_1} R (@Polynomial.{u_1} R h) h (@Semiring.toAddCommMonoid.{u_1} (@Polynomial.{u_1} R h) (@Polynomial.semiring.{u_1} R h)) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_407.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_464.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @RingHom.{u_1, u_1} R R (@Semiring.toNonAssocSemiring.{u_1} R h) (@Semiring.toNonAssocSemiring.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_402.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_465.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Add.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_416.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_466.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → AddCommMonoid.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_412.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_467.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_405.{u_1} R t

@[reducible] noncomputable def ec68089_5993_1_468.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (Prod.{0, u_1} Nat R) :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_5993_1_417.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_469.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → List.{u_1} (@Polynomial.{u_1} R h) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_403.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_470.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_426.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_471.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (t : Prod.{0, u_1} Nat R) → ec68089_5993_1_81.{u_1} R h (ec68089_5993_1_362.{u_1} R t) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_424.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_472.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → List.{u_1} (Prod.{0, u_1} Nat R) → List.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_423.{u_1} R h ts

@[reducible] noncomputable def ec68089_5993_1_475.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → (a : R) → ec68089_5993_1_81.{u_1} R h a :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_428.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_478.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_430.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_479.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_429.{u_1} R h ts

@[reducible] noncomputable def ec68089_5993_1_481.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_443.{u_1} R h motive ts

@[reducible] noncomputable def ec68089_5993_1_482.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_433.{u_1} R h motive t

@[reducible] noncomputable def ec68089_5993_1_483.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_432.{u_1} R h motive t

@[reducible] noncomputable def ec68089_5993_1_488.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_451.{u_1} R h t ts

@[reducible] noncomputable def ec68089_5993_1_490.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_5993_1_434.{u_1} R h h_1 motive

@[reducible] noncomputable def ec68089_5993_1_491.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_447.{u_1} R h motive t ts

@[reducible] noncomputable def ec68089_5993_1_492 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_5993_1_438 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec68089_5993_1_493.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_448.{u_1} R h motive t ts

@[reducible] noncomputable def ec68089_5993_1_494.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_452.{u_1} R h motive t ts

@[reducible] noncomputable def ec68089_5993_1_496 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_5993_1_442 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec68089_5993_1_498 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec68089_5993_1_496 token token_1 token_2 token_3 token_4 token_5)

@[reducible] noncomputable def ec68089_5993_1_499.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @RingHom.{u_1, u_1} R R (@Semiring.toNonAssocSemiring.{u_1} R h) (@Semiring.toNonAssocSemiring.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_464.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_500.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_5993_1_456.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_501.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (Prod.{0, u_1} Nat R) :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_5993_1_468.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_502.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Module.{u_1, u_1} R R h (@Semiring.toAddCommMonoid.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_454.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_503.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → List.{u_1} (@Polynomial.{u_1} R h) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_469.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_504.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @LinearMap.{u_1, u_1, u_1, u_1} R R h h (ec68089_5993_1_83.{u_1} R h) R (@Polynomial.{u_1} R h) (ec68089_5993_1_69.{u_1} R h) (ec68089_5993_1_85.{u_1} R h) (ec68089_5993_1_70.{u_1} R h) (ec68089_5993_1_89.{u_1} R h) → (a : R) → ec68089_5993_1_81.{u_1} R h a :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_462.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_505.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (t : Prod.{0, u_1} Nat R) → ec68089_5993_1_81.{u_1} R h (ec68089_5993_1_71.{u_1} R t) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_460.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_506.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → {β : @Polynomial.{u_1} R h → Type u_1} → [OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (@Polynomial.{u_1} R h)] → [(x : @Polynomial.{u_1} R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} (β x)] → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} ((x : @Polynomial.{u_1} R h) → β x) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @ec68089_5993_1_458.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_507.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_467.{u_1} R t

@[reducible] noncomputable def ec68089_5993_1_508.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → AddCommMonoid.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_466.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_509.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_459.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_510.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → Nat :=
  fun (R : Type u_1) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_461.{u_1} R t

@[reducible] noncomputable def ec68089_5993_1_511.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → R :=
  fun (R : Type u_1) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_455.{u_1} R t

@[reducible] noncomputable def ec68089_5993_1_512.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Nat → @LinearMap.{u_1, u_1, u_1, u_1} R R h h (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R h)) R (@Polynomial.{u_1} R h) (@Semiring.toAddCommMonoid.{u_1} R h) (@Semiring.toAddCommMonoid.{u_1} (@Polynomial.{u_1} R h) (@Polynomial.semiring.{u_1} R h)) (@Semiring.toModule.{u_1} R h) (@Polynomial.module.{u_1, u_1} R h R h (@Semiring.toModule.{u_1} R h)) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_453.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_513.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Zero.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_457.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_514.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Add.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_465.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_515.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Module.{u_1, u_1} R (@Polynomial.{u_1} R h) h (@Semiring.toAddCommMonoid.{u_1} (@Polynomial.{u_1} R h) (@Polynomial.semiring.{u_1} R h)) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_5993_1_463.{u_1} R h

@[reducible] noncomputable def ec68089_5993_1_516.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → List.{u_1} (Prod.{0, u_1} Nat R) → List.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_472.{u_1} R h ts

@[reducible] noncomputable def ec68089_5993_1_518.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_470.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_520.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_479.{u_1} R h ts

@[reducible] noncomputable def ec68089_5993_1_522.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → (a : R) → ec68089_5993_1_81.{u_1} R h a :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_475.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_523.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (t : Prod.{0, u_1} Nat R) → ec68089_5993_1_81.{u_1} R h (ec68089_5993_1_362.{u_1} R t) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_471.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_525.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_478.{u_1} R h t

@[reducible] noncomputable def ec68089_5993_1_527.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_482.{u_1} R h motive t

@[reducible] noncomputable def ec68089_5993_1_533.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_488.{u_1} R h t ts

@[reducible] noncomputable def ec68089_5993_1_534.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_483.{u_1} R h motive t

@[reducible] noncomputable def ec68089_5993_1_535.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_5993_1_490.{u_1} R h h_1 motive

@[reducible] noncomputable def ec68089_5993_1_536.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_481.{u_1} R h motive ts

@[reducible] noncomputable def ec68089_5993_1_538.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_494.{u_1} R h motive t ts

@[reducible] noncomputable def ec68089_5993_1_539.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_493.{u_1} R h motive t ts

@[reducible] noncomputable def ec68089_5993_1_540.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → Prod.{0, u_1} Nat R → List.{u_1} (Prod.{0, u_1} Nat R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (t : Prod.{0, u_1} Nat R) (ts : List.{u_1} (Prod.{0, u_1} Nat R)) ↦ ec68089_5993_1_491.{u_1} R h motive t ts

@[reducible] noncomputable def ec68089_5993_1_542 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_5993_1_496 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec68089_5993_1_543 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_5993_1_498 token token_1 token_2 token_3 token_4 token_5 token_6

@[reducible] noncomputable def ec68089_5993_1_545 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec68089_5993_1_543 token token_1 token_2 token_3 token_4 token_5 token_6)

@[reducible] noncomputable def ec68089_5993_1_553.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → Nat :=
  fun (R : Type u_1) (x : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_76.{u_1} R x

@[reducible] noncomputable def ec68089_5993_1_554.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → R :=
  fun (R : Type u_1) (x : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_71.{u_1} R x

@[reducible] noncomputable def ec68089_5993_1_555.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (x : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_1 (ec68089_5993_1_553.{u_1} R x)

@[reducible] noncomputable def ec68089_5993_1_556.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (x : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_500.{u_1} R h x

@[reducible] noncomputable def ec68089_5993_1_557.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → @LinearMap.{u_1, u_1, u_1, u_1} R R h h (@RingHom.id.{u_1} R (@Semiring.toNonAssocSemiring.{u_1} R h)) R (@Polynomial.{u_1} R h) (@Semiring.toAddCommMonoid.{u_1} R h) (@Semiring.toAddCommMonoid.{u_1} (@Polynomial.{u_1} R h) (@Polynomial.semiring.{u_1} R h)) (@Semiring.toModule.{u_1} R h) (@Polynomial.module.{u_1, u_1} R h R h (@Semiring.toModule.{u_1} R h)) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (x : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_512.{u_1} R h (ec68089_5993_1_553.{u_1} R x)

@[reducible] noncomputable def ec68089_5993_1_558.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (x : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_367.{u_1} R h (ec68089_5993_1_554.{u_1} R x)

@[reducible] noncomputable def ec68089_5993_1_559 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_5993_1_545 token token_1 token_2 token_3 token_4 token_5 token_6

@[reducible] noncomputable def ec68089_5993_1_560.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Prod.{0, u_1} Nat R → (a : R) → ec68089_5993_1_81.{u_1} R h a :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (x : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_504.{u_1} R h (ec68089_5993_1_557.{u_1} R h x)

@[reducible] noncomputable def ec68089_5993_1_563.{u_1} :
    (R : Type u_1) → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (x : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_555.{u_1} R x

@[reducible] noncomputable def ec68089_5993_1_564.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (x : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_558.{u_1} R h x

@[reducible] noncomputable def ec68089_5993_1_565.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → Prod.{0, u_1} Nat R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) (x : Prod.{0, u_1} Nat R) ↦ ec68089_5993_1_556.{u_1} R h x

@[reducible] noncomputable def ec68089_5993_1_567 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 token_7 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_5993_1_559 token token_1 token_2 token_3 token_4 token_5 token_6 token_7

@[reducible] noncomputable def ec68089_14125_1_0 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec68089_14125_1_2 :
    [self : OfNat.{0} Nat (nat_lit 0)] → Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0)

@[reducible] noncomputable def ec68089_14125_1_3 :
    [self : LT.{0} (WithBot.{0} Nat)] → WithBot.{0} Nat → WithBot.{0} Nat → Prop :=
  @LT.lt.{0} (WithBot.{0} Nat)

@[reducible] noncomputable def ec68089_14125_1_4 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec68089_14125_1_5 :
    Preorder.{0} (WithBot.{0} Nat) :=
  @WithBot.instPreorder.{0} Nat Nat.instPreorder

@[reducible] noncomputable def ec68089_14125_1_6 :
    [self : OfNat.{0} Nat (nat_lit 1)] → Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1)

@[reducible] noncomputable def ec68089_14125_1_7 :
    (Nat → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eFind.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec68089_14125_1_8 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec68089_14125_1_9 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec68089_14125_1_10 :
    Nat → Nat :=
  @Nat.cast.{0} Nat instNatCastNat

@[reducible] noncomputable def ec68089_14125_1_11 :
    (Nat → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eInput.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec68089_14125_1_12 :
    LT.{0} Nat :=
  @Preorder.toLT.{0} Nat Nat.instPreorder

@[reducible] noncomputable def ec68089_14125_1_13 :
    Nat → Nat → Prop :=
  @LT.lt.{0} Nat instLTNat

@[reducible] noncomputable def ec68089_14125_1_14 :
    Nat → Nat → Prop :=
  @LE.le.{0} Nat instLENat

@[reducible] noncomputable def ec68089_14125_1_16 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.decEqE.{0} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec68089_14125_1_17 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec68089_14125_1_8

@[reducible] noncomputable def ec68089_14125_1_18 :
    [self : HAdd.{0, 0, 0} Nat Nat Nat] → Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat

@[reducible] noncomputable def ec68089_14125_1_19 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec68089_14125_1_16 OAI.NumberTheory.Transcendence.Effective.can_nat_eq

@[reducible] noncomputable def ec68089_14125_1_20 :
    Nat :=
  @ec68089_14125_1_2 (instOfNatNat (nat_lit 0))

@[reducible] noncomputable def ec68089_14125_1_22 :
    Nat :=
  @ec68089_14125_1_6 (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec68089_14125_1_23 :
    AddZero.{0} Nat :=
  @AddZeroClass.toAddZero.{0} Nat ec68089_14125_1_9

@[reducible] noncomputable def ec68089_14125_1_24 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec68089_14125_1_17

@[reducible] noncomputable def ec68089_14125_1_25 :
    Nat → WithBot.{0} Nat :=
  @Nat.cast.{0} (WithBot.{0} Nat) (@WithBot.instNatCast.{0} Nat instNatCastNat)

@[reducible] noncomputable def ec68089_14125_1_26 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec68089_14125_1_24

@[reducible] noncomputable def ec68089_14125_1_27 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.constNat ec68089_14125_1_22

@[reducible] noncomputable def ec68089_14125_1_28 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.constNat ec68089_14125_1_20

@[reducible] noncomputable def ec68089_14125_1_29 :
    Nat → Nat → Prop :=
  fun (x1 x2 : Nat) ↦ ec68089_14125_1_13 x1 x2

@[reducible] noncomputable def ec68089_14125_1_30 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec68089_14125_1_26

@[reducible] noncomputable def ec68089_14125_1_31 :
    Add.{0} Nat :=
  @AddZero.toAdd.{0} Nat ec68089_14125_1_23

@[reducible] noncomputable def ec68089_14125_1_32 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec68089_14125_1_17 (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec68089_14125_1_33 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec68089_14125_1_26

@[reducible] noncomputable def ec68089_14125_1_34 :
    OAI.NumberTheory.Transcendence.Effective.ERep.{1} (Nat → Nat) :=
  @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (y : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec68089_14125_1_35 :
    Nat → Nat → Nat :=
  @ec68089_14125_1_18 (@instHAdd.{0} Nat instAddNat)

@[reducible] noncomputable def ec68089_14125_1_36 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  ec68089_14125_1_4 ec68089_14125_1_20

@[reducible] noncomputable def ec68089_14125_1_37 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec68089_14125_1_30

@[reducible] noncomputable def ec68089_14125_1_38 :
    WithBot.{0} Nat → WithBot.{0} Nat → Prop :=
  @ec68089_14125_1_3 (@Preorder.toLT.{0} (WithBot.{0} Nat) ec68089_14125_1_5)

@[reducible] noncomputable def ec68089_14125_1_39 :
    WithBot.{0} Nat :=
  ec68089_14125_1_25 ec68089_14125_1_20

@[reducible] noncomputable def ec68089_14125_1_40 :
    Nat :=
  @ec68089_14125_1_2 (@Zero.toOfNat0.{0} Nat (@AddZero.toZero.{0} Nat ec68089_14125_1_23))

@[reducible] noncomputable def ec68089_14125_1_41 :
    Nat → Nat → Nat :=
  @ec68089_14125_1_18 (@instHAdd.{0} Nat ec68089_14125_1_31)

@[reducible] noncomputable def ec68089_14125_1_42 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (x : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ ec68089_14125_1_34) fun (x y : Nat) ↦ ec68089_14125_1_35 x y

@[reducible] noncomputable def ec68089_14125_1_43 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec68089_14125_1_42 OAI.NumberTheory.Transcendence.Effective.eff_nat_add

@[reducible] noncomputable def ec68089_14125_1_51 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  ec68089_14125_1_11 fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} OAI.NumberTheory.Transcendence.Effective.ETask fun (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (OAI.NumberTheory.Transcendence.Effective.eCase (@OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@Eq.{1} Nat n ec68089_14125_1_20) fun (x : @Eq.{1} Nat n ec68089_14125_1_20) ↦ A)) (OAI.NumberTheory.Transcendence.Effective.eArrow (OAI.NumberTheory.Transcendence.Effective.eCase (ec68089_14125_1_11 fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@Eq.{1} Nat n (Nat.succ k)) fun (x : @Eq.{1} Nat n (Nat.succ k)) ↦ A)) (@OAI.NumberTheory.Transcendence.Effective.splitOnE.{1} Nat n A))

@[reducible] noncomputable def ec68089_14125_1_53 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{2} Type fun (ι : Type) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (ι → ι → Prop) fun (r : ι → ι → Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@WellFounded.{1} ι r) fun (x : @WellFounded.{1} ι r) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} OAI.NumberTheory.Transcendence.Effective.ETask fun (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} ((ι → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask) fun (B : (ι → Prop) → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (OAI.NumberTheory.Transcendence.Effective.Tactic.Rec.Measured.{1} ι A B) fun (x : OAI.NumberTheory.Transcendence.Effective.Tactic.Rec.Measured.{1} ι A B) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eAll.{1} ι fun (i : ι) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (B fun (j : ι) ↦ r j i) (B fun (j : ι) ↦ @Eq.{1} ι i j)) A

@[reducible] noncomputable def ec68089_14125_1_55 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec68089_14125_1_53 OAI.NumberTheory.Transcendence.Effective.Tactic.Rec.can_recur.{1}

@[reducible] noncomputable def ec68089_14125_1_86.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → Semiring.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @Polynomial.semiring.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_87.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @Polynomial.natDegree.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_88.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @Polynomial.divX.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_89.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{u_1 + 1} R h

@[reducible] noncomputable def ec68089_14125_1_90.{u_1} :
    (R : Type u_1) → [Zero.{u_1} R] → Type u_1 :=
  fun (R : Type u_1) ↦ @Finsupp.{0, u_1} Nat R

@[reducible] noncomputable def ec68089_14125_1_92.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} R h

@[reducible] noncomputable def ec68089_14125_1_95.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → NonAssocSemiring.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @Semiring.toNonAssocSemiring.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_96.{u_1} :
    (R : Type u_1) → [inst : Zero.{u_1} R] → FunLike.{u_1 + 1, 1, u_1 + 1} (@Finsupp.{0, u_1} Nat R inst) Nat R :=
  fun (R : Type u_1) ↦ @Finsupp.instFunLike.{0, u_1} Nat R

@[reducible] noncomputable def ec68089_14125_1_97.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @Semiring.toAddCommMonoid.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_98.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @Polynomial.degree.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_100.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → [Add.{u_1} (@Polynomial.{u_1} R h)] → HAdd.{u_1, u_1, u_1} (@Polynomial.{u_1} R h) (@Polynomial.{u_1} R h) (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @instHAdd.{u_1} (@Polynomial.{u_1} R h)

@[reducible] noncomputable def ec68089_14125_1_102.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @MulZeroClass.toZero.{u_1} R (@instMulZeroClassOfSemiring.{u_1} R h)

@[reducible] noncomputable def ec68089_14125_1_103.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → NonAssocSemiring.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @Semiring.toNonAssocSemiring.{u_1} (@Polynomial.{u_1} R h) (ec68089_14125_1_86.{u_1} R h)

@[reducible] noncomputable def ec68089_14125_1_107.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → (Nat → R) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{u_1 + 1} (Nat → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, u_1} Nat (fun (a : Nat) ↦ R) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ h)

@[reducible] noncomputable def ec68089_14125_1_108.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → [self : HAdd.{u_1, u_1, u_1} (@Polynomial.{u_1} R h) (@Polynomial.{u_1} R h) (@Polynomial.{u_1} R h)] → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @HAdd.hAdd.{u_1, u_1, u_1} (@Polynomial.{u_1} R h) (@Polynomial.{u_1} R h) (@Polynomial.{u_1} R h)

@[reducible] noncomputable def ec68089_14125_1_109.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @OfNat.ofNat.{u_1} R (nat_lit 0) (@Zero.toOfNat0.{u_1} R (ec68089_14125_1_102.{u_1} R h))

@[reducible] noncomputable def ec68089_14125_1_110.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @AddZero.toZero.{u_1} R (@AddZeroClass.toAddZero.{u_1} R (@AddMonoid.toAddZeroClass.{u_1} R (@AddCommMonoid.toAddMonoid.{u_1} R (ec68089_14125_1_97.{u_1} R h))))

@[reducible] noncomputable def ec68089_14125_1_111.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @Eq.{u_1 + 1} R (ec68089_14125_1_109.{u_1} R h)

@[reducible] noncomputable def ec68089_14125_1_112.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @OfNat.ofNat.{u_1} (@Polynomial.{u_1} R h) (nat_lit 0) (@Zero.toOfNat0.{u_1} (@Polynomial.{u_1} R h) (@Polynomial.instZero.{u_1} R h))

@[reducible] noncomputable def ec68089_14125_1_113.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ motive (ec68089_14125_1_112.{u_1} R h)

@[reducible] noncomputable def ec68089_14125_1_116.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → AddCommMagma.{u_1} (@Polynomial.{u_1} R h) :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @AddCommSemigroup.toAddCommMagma.{u_1} (@Polynomial.{u_1} R h) (@AddCommMonoid.toAddCommSemigroup.{u_1} (@Polynomial.{u_1} R h) (@Semiring.toAddCommMonoid.{u_1} (@Polynomial.{u_1} R h) (ec68089_14125_1_86.{u_1} R h)))

@[reducible] noncomputable def ec68089_14125_1_117.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @ec68089_14125_1_108.{u_1} R h (@ec68089_14125_1_100.{u_1} R h (@Polynomial.instAdd.{u_1} R h))

@[reducible] noncomputable def ec68089_14125_1_118.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @DFunLike.coe.{u_1 + 1, 1, u_1 + 1} (@ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h)) Nat (fun (x : Nat) ↦ R) (@ec68089_14125_1_96.{u_1} R (ec68089_14125_1_102.{u_1} R h))

@[reducible] noncomputable def ec68089_14125_1_119.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @HMul.hMul.{u_1, u_1, u_1} (@Polynomial.{u_1} R h) (@Polynomial.{u_1} R h) (@Polynomial.{u_1} R h) (@instHMul.{u_1} (@Polynomial.{u_1} R h) (@Polynomial.instMul.{u_1} R h)) (@Polynomial.X.{u_1} R h)

@[reducible] noncomputable def ec68089_14125_1_122.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_110.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @DFunLike.coe.{u_1 + 1, 1, u_1 + 1} (@ec68089_14125_1_90.{u_1} R (ec68089_14125_1_110.{u_1} R h)) Nat (fun (x : Nat) ↦ R) (@ec68089_14125_1_96.{u_1} R (ec68089_14125_1_110.{u_1} R h))

@[reducible] noncomputable def ec68089_14125_1_123.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @ec68089_14125_1_108.{u_1} R h (@ec68089_14125_1_100.{u_1} R h (@AddCommMagma.toAdd.{u_1} (@Polynomial.{u_1} R h) (ec68089_14125_1_116.{u_1} R h)))

@[reducible] noncomputable def ec68089_14125_1_125.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → R → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ @DFunLike.coe.{u_1 + 1, u_1 + 1, u_1 + 1} (@RingHom.{u_1, u_1} R (@Polynomial.{u_1} R h) (ec68089_14125_1_95.{u_1} R h) (ec68089_14125_1_103.{u_1} R h)) R (fun (x : R) ↦ @Polynomial.{u_1} R h) (@RingHom.instFunLike.{u_1, u_1} R (@Polynomial.{u_1} R h) (ec68089_14125_1_95.{u_1} R h) (ec68089_14125_1_103.{u_1} R h)) (@Polynomial.C.{u_1} R h)

@[reducible] noncomputable def ec68089_14125_1_131.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_112.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_132.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_87.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_133.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_119.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_134.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_111.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_135.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_118.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_137.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → R → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_125.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_138 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec68089_14125_1_139.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_110.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_140.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_123.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_142.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_117.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_143.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_98.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_144.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_92.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_145.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_88.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_146.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_97.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_147.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_109.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_154.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_14125_1_113.{u_1} R h motive

@[reducible] noncomputable def ec68089_14125_1_155 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec68089_14125_1_138 token)

@[reducible] noncomputable def ec68089_14125_1_160.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_133.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_161.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_132.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_162.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_144.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_163.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_147.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_164.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_145.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_165.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_140.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_166.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_142.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_167.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_143.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_168.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_146.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_170.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_139.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_171.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → R → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_137.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_172.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_135.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_174.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_134.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_175.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_131.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_176 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_155 token token_1

@[reducible] noncomputable def ec68089_14125_1_178.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_14125_1_154.{u_1} R h motive

@[reducible] noncomputable def ec68089_14125_1_183 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec68089_14125_1_176 token token_1)

@[reducible] noncomputable def ec68089_14125_1_190.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_175.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_191.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → R → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_171.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_192.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_170.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_193.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_167.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_194.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_164.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_195.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_162.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_196.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_174.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_197.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_166.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_198.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_172.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_199.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_165.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_200.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_168.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_202.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_160.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_205.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_163.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_206.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (p : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_193.{u_1} R h p

@[reducible] noncomputable def ec68089_14125_1_209 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_183 token token_1 token_2

@[reducible] noncomputable def ec68089_14125_1_211.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_14125_1_178.{u_1} R h motive

@[reducible] noncomputable def ec68089_14125_1_215 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec68089_14125_1_209 token token_1 token_2)

@[reducible] noncomputable def ec68089_14125_1_216.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → Nat → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (p : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_14 (ec68089_14125_1_161.{u_1} R h p)

@[reducible] noncomputable def ec68089_14125_1_223.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (p : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_7 fun (n : Nat) ↦ ec68089_14125_1_216.{u_1} R h p n

@[reducible] noncomputable def ec68089_14125_1_225.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_199.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_226.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_193.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_227.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_194.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_228.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_198.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_229.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_197.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_230.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_190.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_231.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_196.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_232.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → R → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_191.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_233.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_200.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_234.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_202.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_235.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_195.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_238.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_192.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_239.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_205.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_242.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → Nat → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (p : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_216.{u_1} R h p

@[reducible] noncomputable def ec68089_14125_1_243.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (p : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_223.{u_1} R h p

@[reducible] noncomputable def ec68089_14125_1_245.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (p : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_206.{u_1} R h p

@[reducible] noncomputable def ec68089_14125_1_246.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_14125_1_211.{u_1} R h motive

@[reducible] noncomputable def ec68089_14125_1_252 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_215 token token_1 token_2 token_3

@[reducible] noncomputable def ec68089_14125_1_258 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (ec68089_14125_1_252 token token_1 token_2 token_3)

@[reducible] noncomputable def ec68089_14125_1_259 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec68089_14125_1_252 token token_1 token_2 token_3)

@[reducible] noncomputable def ec68089_14125_1_267.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → Nat → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (p : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_242.{u_1} R h p

@[reducible] noncomputable def ec68089_14125_1_268.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (p : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_245.{u_1} R h p

@[reducible] noncomputable def ec68089_14125_1_269.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (p : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_243.{u_1} R h p

@[reducible] noncomputable def ec68089_14125_1_271 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_258 token token_1 token_2 token_3

@[reducible] noncomputable def ec68089_14125_1_273 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_252 token token_1 token_2 token_3

@[reducible] noncomputable def ec68089_14125_1_277 :
    Nat → Nat :=
  fun (n : Nat) ↦ ec68089_14125_1_35 n ec68089_14125_1_22

@[reducible] noncomputable def ec68089_14125_1_278 :
    Nat → WithBot.{0} Nat :=
  fun (n : Nat) ↦ ec68089_14125_1_25 (ec68089_14125_1_277 n)

@[reducible] noncomputable def ec68089_14125_1_279 :
    Nat → Nat :=
  fun (n : Nat) ↦ ec68089_14125_1_10 (ec68089_14125_1_277 n)

@[reducible] noncomputable def ec68089_14125_1_280.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (p : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_268.{u_1} R h p

@[reducible] noncomputable def ec68089_14125_1_281 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ ec68089_14125_1_4 (ec68089_14125_1_277 n)

@[reducible] noncomputable def ec68089_14125_1_282 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_273 token token_1 token_2 token_3

@[reducible] noncomputable def ec68089_14125_1_286 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_271 token token_1 token_2 token_3

@[reducible] noncomputable def ec68089_14125_1_287.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (p : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_280.{u_1} R h p

@[reducible] noncomputable def ec68089_14125_1_291 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_282 token token_1 token_2 token_3

@[reducible] noncomputable def ec68089_14125_1_293.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_228.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_294.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_227.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_295.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_225.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_296.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_239.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_297.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_230.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_298.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_234.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_299.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → R → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_232.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_300 :
    Nat → Nat → Prop :=
  fun (h : Nat) ↦ @Eq.{1} Nat h

@[reducible] noncomputable def ec68089_14125_1_301.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_233.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_305.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_238.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_306.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_229.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_307.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_235.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_308.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_226.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_309.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_231.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_313.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_14125_1_246.{u_1} R h motive

@[reducible] noncomputable def ec68089_14125_1_319 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_259 token token_1 token_2 token_3

@[reducible] noncomputable def ec68089_14125_1_322.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_296.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_325.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_297.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_326.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_308.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_327.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_301.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_329.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_309.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_330.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_307.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_332.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → R → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_299.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_333 :
    Nat → Nat → Prop :=
  fun (n : Nat) ↦ @Eq.{1} Nat n

@[reducible] noncomputable def ec68089_14125_1_334.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_306.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_335.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_294.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_336 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.splitOnE.{1} Nat n

@[reducible] noncomputable def ec68089_14125_1_337.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_295.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_338.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_293.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_339.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_305.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_340.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_298.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_342.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_14125_1_313.{u_1} R h motive

@[reducible] noncomputable def ec68089_14125_1_349 :
    (n : Nat) → (ec68089_14125_1_333 n ec68089_14125_1_20 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (ec68089_14125_1_333 n ec68089_14125_1_20)

@[reducible] noncomputable def ec68089_14125_1_352 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_319 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec68089_14125_1_353 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec68089_14125_1_352 token token_1 token_2 token_3 token_4)

@[reducible] noncomputable def ec68089_14125_1_355 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (ec68089_14125_1_352 token token_1 token_2 token_3 token_4) OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec68089_14125_1_360.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_330.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_361.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_329.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_362.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_327.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_364.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_338.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_367.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_340.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_368.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_335.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_369.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_339.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_370.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_326.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_371.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → R → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_332.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_372.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_322.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_373.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_334.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_374.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_337.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_375.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_325.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_382.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_14125_1_342.{u_1} R h motive

@[reducible] noncomputable def ec68089_14125_1_388 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_355 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec68089_14125_1_392 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_353 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec68089_14125_1_396 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec68089_14125_1_392 token token_1 token_2 token_3 token_4 token_5)

@[reducible] noncomputable def ec68089_14125_1_399 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (ec68089_14125_1_392 token token_1 token_2 token_3 token_4 token_5)

@[reducible] noncomputable def ec68089_14125_1_401 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_399 token token_1 token_2 token_3 token_4 token_5 OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec68089_14125_1_404.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_361.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_405.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → R → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_371.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_406.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_360.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_407.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_367.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_408.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_369.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_410.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_362.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_412.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_375.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_413.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_372.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_414.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_370.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_415.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_364.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_416.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_368.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_417.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_373.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_419.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_374.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_423.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_14125_1_382.{u_1} R h motive

@[reducible] noncomputable def ec68089_14125_1_431 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_388 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec68089_14125_1_437 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_396 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec68089_14125_1_438 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_401 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec68089_14125_1_445.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_413.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_446.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_415.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_447.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_404.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_449.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_412.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_450.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_414.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_451.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_14125_1_423.{u_1} R h motive

@[reducible] noncomputable def ec68089_14125_1_454 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_431 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec68089_14125_1_455 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_438 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec68089_14125_1_456 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_437 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec68089_14125_1_458.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_445.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_459.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_446.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_460.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_450.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_461.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_447.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_463.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_449.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_465.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_14125_1_451.{u_1} R h motive

@[reducible] noncomputable def ec68089_14125_1_466 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_456 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec68089_14125_1_467.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_461.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_468.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_458.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_469.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_463.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_470.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_14125_1_465.{u_1} R h motive

@[reducible] noncomputable def ec68089_14125_1_472 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_466 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec68089_14125_1_474.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_467.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_475.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_469.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_476.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_468.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_478.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec68089_14125_1_470.{u_1} R h motive

@[reducible] noncomputable def ec68089_14125_1_479 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_472 token token_1 token_2 token_3 token_4 token_5 token_6

@[reducible] noncomputable def ec68089_14125_1_480 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (ec68089_14125_1_479 token token_1 token_2 token_3 token_4 token_5 token_6) ec68089_14125_1_26

@[reducible] noncomputable def ec68089_14125_1_481.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_476.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_482.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R → Prop :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_474.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_486.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_413.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_487.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → R → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_405.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_488.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_408.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_489.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_415.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_490.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_419.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_491.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_406.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_492.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_414.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_493.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_417.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_494.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_416.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_495.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_407.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_499.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_410.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_500 :
    Nat → WithBot.{0} Nat :=
  fun (n : Nat) ↦ ec68089_14125_1_25 (Nat.succ n)

@[reducible] noncomputable def ec68089_14125_1_509 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_431 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec68089_14125_1_512 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_437 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec68089_14125_1_514 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_438 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec68089_14125_1_516.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_495.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_517.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → R → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_487.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_518.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_486.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_519.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_499.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_520.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_491.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_522.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_493.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_524.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_488.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_525.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_494.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_527.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_489.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_528.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_490.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_529.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_492.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_537 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_509 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec68089_14125_1_540 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 token_5 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_514 token token_1 token_2 token_3 token_4 token_5

@[reducible] noncomputable def ec68089_14125_1_543 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_512 token token_1 token_2 token_3 token_4 token_5 token_6

@[reducible] noncomputable def ec68089_14125_1_545 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec68089_14125_1_543 token token_1 token_2 token_3 token_4 token_5 token_6)

@[reducible] noncomputable def ec68089_14125_1_548.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_520.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_549.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → R → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_517.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_550.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_529.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_551.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_528.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_552.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_519.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_554.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_527.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_555.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_516.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_557.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_518.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_558.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_524.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_559.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_522.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_560.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_525.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_572 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_545 token token_1 token_2 token_3 token_4 token_5 token_6

@[reducible] noncomputable def ec68089_14125_1_575 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_543 token token_1 token_2 token_3 token_4 token_5 token_6

@[reducible] noncomputable def ec68089_14125_1_576.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @ec68089_14125_1_90.{u_1} R (ec68089_14125_1_102.{u_1} R h) → Nat → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_554.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_577.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → R → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_549.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_578.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_552.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_579.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_551.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_581.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_550.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_583.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_548.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_584.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_559.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_585.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_558.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_587.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_557.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_588.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (q : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_560.{u_1} R h q

@[reducible] noncomputable def ec68089_14125_1_594.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (q : @Polynomial.{u_1} R h) ↦ motive (ec68089_14125_1_588.{u_1} R h q)

@[reducible] noncomputable def ec68089_14125_1_599.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (q : @Polynomial.{u_1} R h) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec68089_14125_1_594.{u_1} R h motive q)

@[reducible] noncomputable def ec68089_14125_1_601.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (q : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_555.{u_1} R h (ec68089_14125_1_588.{u_1} R h q)

@[reducible] noncomputable def ec68089_14125_1_609 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_572 token token_1 token_2 token_3 token_4 token_5 token_6

@[reducible] noncomputable def ec68089_14125_1_615.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_578.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_616.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_585.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_617.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_583.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_618.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → WithBot.{0} Nat :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_581.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_620.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_587.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_627.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (q : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_601.{u_1} R h q

@[reducible] noncomputable def ec68089_14125_1_631.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (q : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_588.{u_1} R h q

@[reducible] noncomputable def ec68089_14125_1_637.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (q : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_594.{u_1} R h motive q

@[reducible] noncomputable def ec68089_14125_1_641.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (q : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_599.{u_1} R h motive q

@[reducible] noncomputable def ec68089_14125_1_647 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 token_7 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_609 token token_1 token_2 token_3 token_4 token_5 token_6 token_7

@[reducible] noncomputable def ec68089_14125_1_648 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EProg → OAI.NumberTheory.Transcendence.Effective.ETask → Prop :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 token_7 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.Runs (ec68089_14125_1_647 token token_1 token_2 token_3 token_4 token_5 token_6 token_7)

@[reducible] noncomputable def ec68089_14125_1_660.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → Zero.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_616.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_661.{u_1} :
    (R : Type u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{u_1 + 1} R) ↦ ec68089_14125_1_617.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_662.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → AddCommMonoid.{u_1} R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_615.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_664.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → @Polynomial.{u_1} R h → @Polynomial.{u_1} R h :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (q : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_627.{u_1} R h q

@[reducible] noncomputable def ec68089_14125_1_673.{u_1} :
    (R : Type u_1) → (h : Semiring.{u_1} R) → (@Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) → @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) (motive : @Polynomial.{u_1} R h → OAI.NumberTheory.Transcendence.Effective.ETask) (q : @Polynomial.{u_1} R h) ↦ ec68089_14125_1_641.{u_1} R h motive q

@[reducible] noncomputable def ec68089_14125_1_677 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 token_5 token_6 token_7 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec68089_14125_1_647 token token_1 token_2 token_3 token_4 token_5 token_6 token_7

@[reducible] noncomputable def ec68089_14125_1_680 :
    (α : Type) → LT.{0} α → α → α → Prop :=
  fun (α : Type) (inst : LT.{0} α) ↦ @LT.lt.{0} α inst

@[reducible] noncomputable def ec68089_14125_1_681 :
    (α : Type) → AddZeroClass.{0} α → AddZero.{0} α :=
  fun (α : Type) (inst : AddZeroClass.{0} α) ↦ @AddZeroClass.toAddZero.{0} α inst

@[reducible] noncomputable def ec68089_14125_1_682.{u_1} :
    (R : Type u_1) → Semiring.{u_1} R → R :=
  fun (R : Type u_1) (h : Semiring.{u_1} R) ↦ ec68089_14125_1_620.{u_1} R h

@[reducible] noncomputable def ec68089_14125_1_683 :
    Nat → Nat :=
  fun (m : Nat) ↦ ec68089_14125_1_35 m ec68089_14125_1_22

end OAI.NumberTheory.Transcendence.Effective.Poly
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_MvPolynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

@[reducible] noncomputable def ec33358_3464_1_0 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec33358_3464_1_6.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{ec_u_1} R h

@[reducible] noncomputable def ec33358_3464_1_7.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.monomial.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_3464_1_8.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → NonAssocSemiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_3464_1_9.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_3464_1_6.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toModule.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_3464_1_10.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_3464_1_12.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (inst : Zero.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0 → R → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R inst :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ @Finsupp.single.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R

@[reducible] noncomputable def ec33358_3464_1_13.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ @Prod.snd.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R

@[reducible] noncomputable def ec33358_3464_1_14.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (inst : AddZeroClass.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@AddZero.toZero.{ec_u_1} R (@AddZeroClass.toAddZero.{ec_u_1} R inst))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ @Finsupp.instAdd.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R

@[reducible] noncomputable def ec33358_3464_1_15.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (inst : Zero.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R inst) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ @Finsupp.instZero.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R

@[reducible] noncomputable def ec33358_3464_1_16.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ @Prod.fst.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R

@[reducible] noncomputable def ec33358_3464_1_17.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → {β : Type (max ec_u_1 ec_u_2)} → (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → β) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → List.{max ec_u_1 ec_u_2} β :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ @List.map.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)

@[reducible] noncomputable def ec33358_3464_1_18.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ @List.nil.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)

@[reducible] noncomputable def ec33358_3464_1_19.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Zero.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_3464_1_20.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ @List.cons.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)

@[reducible] noncomputable def ec33358_3464_1_22.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_3464_1_8.{ec_u_1} R h) (ec33358_3464_1_8.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @RingHom.id.{ec_u_1} R (ec33358_3464_1_8.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_3464_1_23.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddZeroClass.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoid.toAddZeroClass.{ec_u_1} R (@AddCommMonoid.toAddMonoid.{ec_u_1} R (ec33358_3464_1_10.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_3464_1_24.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) (ec33358_3464_1_6.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) (ec33358_3464_1_6.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_3464_1_25.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) (ec33358_3464_1_6.{ec_u_1} R h) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.coeff.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) (ec33358_3464_1_6.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_3464_1_26.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (p : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ ec33358_3464_1_25.{ec_u_1, ec_u_2} R σ h p

@[reducible] noncomputable def ec33358_3464_1_28.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Zero.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @AddZero.toZero.{ec_u_1} R (@AddZeroClass.toAddZero.{ec_u_1} R (ec33358_3464_1_23.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_3464_1_29.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) (ec33358_3464_1_6.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) (ec33358_3464_1_6.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)

@[reducible] noncomputable def ec33358_3464_1_30.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@AddZero.toZero.{ec_u_1} R (@AddZeroClass.toAddZero.{ec_u_1} R (ec33358_3464_1_23.{ec_u_1} R h)))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_14.{ec_u_1, ec_u_2} R σ (ec33358_3464_1_23.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_3464_1_33.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) (ec33358_3464_1_6.{ec_u_1} R h)) (ec33358_3464_1_6.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) (ec33358_3464_1_6.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) (ec33358_3464_1_6.{ec_u_1} R h) (ec33358_3464_1_6.{ec_u_1} R h) (ec33358_3464_1_9.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_3464_1_36.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0 → R → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_12.{ec_u_1, ec_u_2} R σ (ec33358_3464_1_28.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_3464_1_37.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_15.{ec_u_1, ec_u_2} R σ (ec33358_3464_1_28.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_3464_1_41.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MulZeroClass.toZero.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@instMulZeroClassOfSemiring.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_3464_1_29.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_3464_1_42.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Distrib.toAdd.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@instDistribOfSemiring.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_3464_1_29.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_3464_1_45.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (p : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) ↦ ec33358_3464_1_36.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_16.{ec_u_1, ec_u_2} R σ p) (ec33358_3464_1_13.{ec_u_1, ec_u_2} R σ p)

@[reducible] noncomputable def ec33358_3464_1_47.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_19.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OfNat.ofNat.{max ec_u_1 ec_u_2} (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_19.{ec_u_1} R h)) (nat_lit 0) (@Zero.toOfNat0.{max ec_u_1 ec_u_2} (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_19.{ec_u_1} R h)) (ec33358_3464_1_15.{ec_u_1, ec_u_2} R σ (ec33358_3464_1_19.{ec_u_1} R h)))

@[reducible] noncomputable def ec33358_3464_1_48.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @List.sum.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_3464_1_42.{ec_u_1, ec_u_2} R σ h) (ec33358_3464_1_41.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_3464_1_49.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @List.sum.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_3464_1_42.{ec_u_1, ec_u_2} R σ h) (ec33358_3464_1_41.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_3464_1_50.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OfNat.ofNat.{max ec_u_1 ec_u_2} (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h)) (nat_lit 0) (@Zero.toOfNat0.{max ec_u_1 ec_u_2} (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h)) (ec33358_3464_1_37.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_3464_1_51.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_19.{ec_u_1} R h) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_19.{ec_u_1} R h) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_19.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @HAdd.hAdd.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_19.{ec_u_1} R h)) (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_19.{ec_u_1} R h)) (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_19.{ec_u_1} R h)) (@instHAdd.{max ec_u_1 ec_u_2} (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_19.{ec_u_1} R h)) (ec33358_3464_1_14.{ec_u_1, ec_u_2} R σ (@AddMonoid.toAddZeroClass.{ec_u_1} R (@AddMonoidWithOne.toAddMonoid.{ec_u_1} R (@AddCommMonoidWithOne.toAddMonoidWithOne.{ec_u_1} R (@NonAssocSemiring.toAddCommMonoidWithOne.{ec_u_1} R (ec33358_3464_1_8.{ec_u_1} R h)))))))

@[reducible] noncomputable def ec33358_3464_1_52.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @HAdd.hAdd.{max ec_u_2 ec_u_1, max ec_u_2 ec_u_1, max ec_u_2 ec_u_1} (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h)) (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h)) (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h)) (@instHAdd.{max ec_u_2 ec_u_1} (@Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h)) (ec33358_3464_1_30.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_3464_1_53.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_3464_1_6.{ec_u_1} R h) (ec33358_3464_1_6.{ec_u_1} R h) (ec33358_3464_1_22.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_3464_1_10.{ec_u_1} R h) (ec33358_3464_1_24.{ec_u_1, ec_u_2} R σ h) (ec33358_3464_1_9.{ec_u_1} R h) (ec33358_3464_1_33.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @DFunLike.coe.{max (ec_u_2 + 1) (ec_u_1 + 1), ec_u_1 + 1, max (ec_u_2 + 1) (ec_u_1 + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_3464_1_6.{ec_u_1} R h) (ec33358_3464_1_6.{ec_u_1} R h) (ec33358_3464_1_22.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_3464_1_10.{ec_u_1} R h) (ec33358_3464_1_24.{ec_u_1, ec_u_2} R σ h) (ec33358_3464_1_9.{ec_u_1} R h) (ec33358_3464_1_33.{ec_u_1, ec_u_2} R σ h)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_2 ec_u_1} R R R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_3464_1_6.{ec_u_1} R h) (ec33358_3464_1_6.{ec_u_1} R h) (ec33358_3464_1_10.{ec_u_1} R h) (ec33358_3464_1_24.{ec_u_1, ec_u_2} R σ h) (ec33358_3464_1_9.{ec_u_1} R h) (ec33358_3464_1_33.{ec_u_1, ec_u_2} R σ h) (ec33358_3464_1_22.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_3464_1_54.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (t : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) ↦ ec33358_3464_1_53.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_7.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_16.{ec_u_1, ec_u_2} R σ t)) (ec33358_3464_1_13.{ec_u_1, ec_u_2} R σ t)

@[reducible] noncomputable def ec33358_3464_1_55.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @List.map.{max ec_u_1 ec_u_2, max ec_u_2 ec_u_1} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_3464_1_54.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_3464_1_56.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_3464_1_17.{ec_u_1, ec_u_2} R σ (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_3464_1_54.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_3464_1_57.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_55.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_18.{ec_u_1, ec_u_2} R σ)

@[reducible] noncomputable def ec33358_3464_1_58.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_49.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_57.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_3464_1_59.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_25.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_58.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_3464_1_61.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_6.{ec_u_1} R h

@[reducible] noncomputable def ec33358_3464_1_62.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Zero.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_19.{ec_u_1} R h

@[reducible] noncomputable def ec33358_3464_1_63.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (head : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) ↦ ec33358_3464_1_13.{ec_u_1, ec_u_2} R σ head

@[reducible] noncomputable def ec33358_3464_1_65.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) (ec33358_3464_1_6.{ec_u_1} R h) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_25.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_3464_1_66.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_42.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_3464_1_67.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_49.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_3464_1_68.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_56.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_3464_1_69.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_48.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_3464_1_70.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_55.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_3464_1_71.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_52.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_3464_1_73.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → @Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (head : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) ↦ ec33358_3464_1_16.{ec_u_1, ec_u_2} R σ head

@[reducible] noncomputable def ec33358_3464_1_75.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (tail : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)) ↦ ec33358_3464_1_68.{ec_u_1, ec_u_2} R σ h tail

@[reducible] noncomputable def ec33358_3464_1_76.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (head : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) (tail : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)) ↦ ec33358_3464_1_20.{ec_u_1, ec_u_2} R σ head tail

@[reducible] noncomputable def ec33358_3464_1_77.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (tail : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)) ↦ ec33358_3464_1_69.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_75.{ec_u_1, ec_u_2} R σ h tail)

@[reducible] noncomputable def ec33358_3464_1_78.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (tail : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)) ↦ ec33358_3464_1_65.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_67.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_70.{ec_u_1, ec_u_2} R σ h tail))

@[reducible] noncomputable def ec33358_3464_1_79.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_62.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (head : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) ↦ ec33358_3464_1_12.{ec_u_1, ec_u_2} R σ (ec33358_3464_1_62.{ec_u_1} R h) (ec33358_3464_1_73.{ec_u_1, ec_u_2} R σ head) (ec33358_3464_1_63.{ec_u_1, ec_u_2} R σ head)

@[reducible] noncomputable def ec33358_3464_1_80.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (head : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) ↦ ec33358_3464_1_71.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_36.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_73.{ec_u_1, ec_u_2} R σ head) (ec33358_3464_1_63.{ec_u_1, ec_u_2} R σ head))

@[reducible] noncomputable def ec33358_3464_1_81.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (head : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) ↦ ec33358_3464_1_53.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_7.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_73.{ec_u_1, ec_u_2} R σ head)) (ec33358_3464_1_63.{ec_u_1, ec_u_2} R σ head)

@[reducible] noncomputable def ec33358_3464_1_82.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (head : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) (tail : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)) ↦ ec33358_3464_1_65.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_67.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_70.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_76.{ec_u_1, ec_u_2} R σ head tail)))

@[reducible] noncomputable def ec33358_3464_1_84.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (head : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) ↦ ec33358_3464_1_65.{ec_u_1, ec_u_2} R σ h (@AddMonoidAlgebra.single.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) (ec33358_3464_1_61.{ec_u_1} R h) (ec33358_3464_1_73.{ec_u_1, ec_u_2} R σ head) (ec33358_3464_1_63.{ec_u_1, ec_u_2} R σ head))

@[reducible] noncomputable def ec33358_3464_1_85.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → List.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (head : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) (tail : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)) ↦ @List.cons.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_3464_1_81.{ec_u_1, ec_u_2} R σ h head) (ec33358_3464_1_75.{ec_u_1, ec_u_2} R σ h tail)

@[reducible] noncomputable def ec33358_3464_1_86.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_19.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (head : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) (tail : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)) ↦ ec33358_3464_1_51.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_65.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_81.{ec_u_1, ec_u_2} R σ h head)) (ec33358_3464_1_65.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_77.{ec_u_1, ec_u_2} R σ h tail))

@[reducible] noncomputable def ec33358_3464_1_87.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (ec33358_3464_1_28.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (head : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) (tail : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)) ↦ ec33358_3464_1_71.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_84.{ec_u_1, ec_u_2} R σ h head) (ec33358_3464_1_78.{ec_u_1, ec_u_2} R σ h tail)

@[reducible] noncomputable def ec33358_3464_1_88.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (head : Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) (tail : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)) ↦ @HAdd.hAdd.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@instHAdd.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_3464_1_66.{ec_u_1, ec_u_2} R σ h)) (ec33358_3464_1_81.{ec_u_1, ec_u_2} R σ h head) (ec33358_3464_1_77.{ec_u_1, ec_u_2} R σ h tail)

@[reducible] noncomputable def ec33358_3464_1_91 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_3464_1_92.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_6.{ec_u_1} R h

@[reducible] noncomputable def ec33358_3464_1_93.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) (ec33358_3464_1_6.{ec_u_1} R h) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_25.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_3464_1_94.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_49.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_3464_1_96.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_55.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_3464_1_102.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (p : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ ec33358_3464_1_26.{ec_u_1, ec_u_2} R σ h p

@[reducible] noncomputable def ec33358_3464_1_107.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_96.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_3464_1_108.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_2 ec_u_1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_3464_1_94.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_3464_1_109.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (p : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ ec33358_3464_1_102.{ec_u_1, ec_u_2} R σ h p

@[reducible] noncomputable def ec33358_3464_1_115.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (l : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)) ↦ ec33358_3464_1_108.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_107.{ec_u_1, ec_u_2} R σ h l)

@[reducible] noncomputable def ec33358_3464_1_116.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (l : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)) ↦ ec33358_3464_1_93.{ec_u_1, ec_u_2} R σ h (ec33358_3464_1_115.{ec_u_1, ec_u_2} R σ h l)

@[reducible] noncomputable def ec33358_3464_1_118.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (p : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ ec33358_3464_1_109.{ec_u_1, ec_u_2} R σ h p

@[reducible] noncomputable def ec33358_3464_1_119.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (l : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)) ↦ ec33358_3464_1_115.{ec_u_1, ec_u_2} R σ h l

@[reducible] noncomputable def ec33358_3464_1_120.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_3464_1_6.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (l : List.{max ec_u_1 ec_u_2} (Prod.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_3464_1_0) R)) ↦ ec33358_3464_1_116.{ec_u_1, ec_u_2} R σ h l

@[reducible] noncomputable def ec33358_4551_1_0 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec33358_4551_1_1 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_4551_1_2 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec33358_4551_1_3 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_4551_1_0

@[reducible] noncomputable def ec33358_4551_1_4 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_4551_1_3

@[reducible] noncomputable def ec33358_4551_1_5 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec33358_4551_1_6 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_4551_1_4

@[reducible] noncomputable def ec33358_4551_1_7 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_4551_1_6

@[reducible] noncomputable def ec33358_4551_1_8.{ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (α : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} (List.{ec_u_1} α → Multiset.{ec_u_1} α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, ec_u_1} (List.{ec_u_1} α) (fun (l : List.{ec_u_1} α) ↦ Multiset.{ec_u_1} α) (@OAI.NumberTheory.Transcendence.Effective.repList.{ec_u_1} α inst) fun (x : List.{ec_u_1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.repMultiset.{ec_u_1} α inst) fun (l : List.{ec_u_1} α) ↦ @Multiset.ofList.{ec_u_1} α l

@[reducible] noncomputable def ec33358_4551_1_11.{ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (α : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (List.{ec_u_1} α → OAI.NumberTheory.Transcendence.Effective.ETask) fun (A : List.{ec_u_1} α → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (A (@List.nil.{ec_u_1} α)) (OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} α inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} (List.{ec_u_1} α) (@OAI.NumberTheory.Transcendence.Effective.repList.{ec_u_1} α inst) fun (xs : List.{ec_u_1} α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (A xs) (A (@List.cons.{ec_u_1} α x xs))) (@OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} (List.{ec_u_1} α) (@OAI.NumberTheory.Transcendence.Effective.repList.{ec_u_1} α inst) fun (l : List.{ec_u_1} α) ↦ A l))

@[reducible] noncomputable def ec33358_4551_1_12.{ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (α : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} (Multiset.{ec_u_1} α) (@OAI.NumberTheory.Transcendence.Effective.repMultiset.{ec_u_1} α inst) fun (s : Multiset.{ec_u_1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} OAI.NumberTheory.Transcendence.Effective.ETask fun (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (OAI.NumberTheory.Transcendence.Effective.eCase (@OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} (List.{ec_u_1} α) (@OAI.NumberTheory.Transcendence.Effective.repList.{ec_u_1} α inst) fun (l : List.{ec_u_1} α) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@Eq.{ec_u_1 + 1} (Multiset.{ec_u_1} α) s (@Multiset.ofList.{ec_u_1} α l)) fun (x : @Eq.{ec_u_1 + 1} (Multiset.{ec_u_1} α) s (@Multiset.ofList.{ec_u_1} α l)) ↦ A)) (@OAI.NumberTheory.Transcendence.Effective.splitOnE.{ec_u_1 + 1} (Multiset.{ec_u_1} α) s A)

@[reducible] noncomputable def ec33358_4551_1_13.{ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_4551_1_11.{ec_u_1} OAI.NumberTheory.Transcendence.Effective.can_list_induction.{ec_u_1}

@[reducible] noncomputable def ec33358_4551_1_16.{ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec33358_4551_1_13.{ec_u_1} ec33358_4551_1_4

@[reducible] noncomputable def ec33358_4551_1_21.{ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (M : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (AddCommMonoid.{ec_u_1} M) fun [inst : AddCommMonoid.{ec_u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (N : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (AddCommMonoid.{ec_u_1} N) fun [inst_2 : AddCommMonoid.{ec_u_1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} N) fun [inst_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} (@AddMonoidHom.{ec_u_1, ec_u_1} M N (@AddZeroClass.toAddZero.{ec_u_1} M (@AddMonoid.toAddZeroClass.{ec_u_1} M (@AddCommMonoid.toAddMonoid.{ec_u_1} M inst))) (@AddZeroClass.toAddZero.{ec_u_1} N (@AddMonoid.toAddZeroClass.{ec_u_1} N (@AddCommMonoid.toAddMonoid.{ec_u_1} N inst_2)))) (@OAI.NumberTheory.Transcendence.Effective.repAddHom.{ec_u_1, ec_u_1} M N (@AddMonoid.toAddZeroClass.{ec_u_1} M (@AddCommMonoid.toAddMonoid.{ec_u_1} M inst)) (@AddMonoid.toAddZeroClass.{ec_u_1} N (@AddCommMonoid.toAddMonoid.{ec_u_1} N inst_2)) inst_1 inst_3) fun (f : @AddMonoidHom.{ec_u_1, ec_u_1} M N (@AddZeroClass.toAddZero.{ec_u_1} M (@AddMonoid.toAddZeroClass.{ec_u_1} M (@AddCommMonoid.toAddMonoid.{ec_u_1} M inst))) (@AddZeroClass.toAddZero.{ec_u_1} N (@AddMonoid.toAddZeroClass.{ec_u_1} N (@AddCommMonoid.toAddMonoid.{ec_u_1} N inst_2)))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} (M → N) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, ec_u_1} M (fun (a : M) ↦ N) inst_1 fun (x : M) ↦ inst_3) (@DFunLike.coe.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@AddMonoidHom.{ec_u_1, ec_u_1} M N (@AddZeroClass.toAddZero.{ec_u_1} M (@AddMonoid.toAddZeroClass.{ec_u_1} M (@AddCommMonoid.toAddMonoid.{ec_u_1} M inst))) (@AddZeroClass.toAddZero.{ec_u_1} N (@AddMonoid.toAddZeroClass.{ec_u_1} N (@AddCommMonoid.toAddMonoid.{ec_u_1} N inst_2)))) M (fun (x : M) ↦ N) (@AddMonoidHom.instFunLike.{ec_u_1, ec_u_1} M N (@AddZeroClass.toAddZero.{ec_u_1} M (@AddMonoid.toAddZeroClass.{ec_u_1} M (@AddCommMonoid.toAddMonoid.{ec_u_1} M inst))) (@AddZeroClass.toAddZero.{ec_u_1} N (@AddMonoid.toAddZeroClass.{ec_u_1} N (@AddCommMonoid.toAddMonoid.{ec_u_1} N inst_2)))) f)

@[reducible] noncomputable def ec33358_4551_1_24.{ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (M : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (AddCommMonoid.{ec_u_1} M) fun [inst : AddCommMonoid.{ec_u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (N : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (AddCommMonoid.{ec_u_1} N) fun [inst_2 : AddCommMonoid.{ec_u_1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} N) fun [inst_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} (@AddEquiv.{ec_u_1, ec_u_1} M N (@AddCommMagma.toAdd.{ec_u_1} M (@AddCommSemigroup.toAddCommMagma.{ec_u_1} M (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} M inst))) (@AddCommMagma.toAdd.{ec_u_1} N (@AddCommSemigroup.toAddCommMagma.{ec_u_1} N (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} N inst_2)))) (@OAI.NumberTheory.Transcendence.Effective.repAddEquiv.{ec_u_1, ec_u_1} M N (@AddCommMagma.toAdd.{ec_u_1} M (@AddCommSemigroup.toAddCommMagma.{ec_u_1} M (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} M inst))) (@AddCommMagma.toAdd.{ec_u_1} N (@AddCommSemigroup.toAddCommMagma.{ec_u_1} N (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} N inst_2))) inst_1 inst_3) fun (e : @AddEquiv.{ec_u_1, ec_u_1} M N (@AddCommMagma.toAdd.{ec_u_1} M (@AddCommSemigroup.toAddCommMagma.{ec_u_1} M (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} M inst))) (@AddCommMagma.toAdd.{ec_u_1} N (@AddCommSemigroup.toAddCommMagma.{ec_u_1} N (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} N inst_2)))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} (M → N) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, ec_u_1} M (fun (a : M) ↦ N) inst_1 fun (x : M) ↦ inst_3) (@DFunLike.coe.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@AddEquiv.{ec_u_1, ec_u_1} M N (@AddCommMagma.toAdd.{ec_u_1} M (@AddCommSemigroup.toAddCommMagma.{ec_u_1} M (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} M inst))) (@AddCommMagma.toAdd.{ec_u_1} N (@AddCommSemigroup.toAddCommMagma.{ec_u_1} N (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} N inst_2)))) M (fun (x : M) ↦ N) (@EquivLike.toFunLike.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@AddEquiv.{ec_u_1, ec_u_1} M N (@AddCommMagma.toAdd.{ec_u_1} M (@AddCommSemigroup.toAddCommMagma.{ec_u_1} M (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} M inst))) (@AddCommMagma.toAdd.{ec_u_1} N (@AddCommSemigroup.toAddCommMagma.{ec_u_1} N (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} N inst_2)))) M N (@AddEquiv.instEquivLike.{ec_u_1, ec_u_1} M N (@AddCommMagma.toAdd.{ec_u_1} M (@AddCommSemigroup.toAddCommMagma.{ec_u_1} M (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} M inst))) (@AddCommMagma.toAdd.{ec_u_1} N (@AddCommSemigroup.toAddCommMagma.{ec_u_1} N (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} N inst_2))))) e)

@[reducible] noncomputable def ec33358_4551_1_45.{ec_u_1} :
    (σ : Type ec_u_1) → Add.{ec_u_1} (Multiset.{ec_u_1} σ) → HAdd.{ec_u_1, ec_u_1, ec_u_1} (Multiset.{ec_u_1} σ) (Multiset.{ec_u_1} σ) (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) ↦ @instHAdd.{ec_u_1} (Multiset.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_46.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (List.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.repList.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_48.{ec_u_1} :
    (σ : Type ec_u_1) → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.splitOnE.{ec_u_1 + 1} (Multiset.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_49.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} σ h

@[reducible] noncomputable def ec33358_4551_1_50.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} σ h

@[reducible] noncomputable def ec33358_4551_1_51.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.repMultiset.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_52.{ec_u_1} :
    (σ : Type ec_u_1) → Zero.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) :=
  fun (σ : Type ec_u_1) ↦ @Finsupp.instZero.{ec_u_1, 0} σ Nat ec33358_4551_1_2

@[reducible] noncomputable def ec33358_4551_1_53.{ec_u_1} :
    (σ : Type ec_u_1) → σ → Nat → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) ↦ @Finsupp.single.{ec_u_1, 0} σ Nat ec33358_4551_1_2

@[reducible] noncomputable def ec33358_4551_1_54.{ec_u_1} :
    (σ : Type ec_u_1) → AddZeroClass.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat ec33358_4551_1_1))) :=
  fun (σ : Type ec_u_1) ↦ @Finsupp.instAddZeroClass.{ec_u_1, 0} σ Nat ec33358_4551_1_1

@[reducible] noncomputable def ec33358_4551_1_55.{ec_u_1} :
    (σ : Type ec_u_1) → AddCommMonoid.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) :=
  fun (σ : Type ec_u_1) ↦ @Finsupp.instAddCommMonoid.{ec_u_1, 0} σ Nat Nat.instAddCommMonoid

@[reducible] noncomputable def ec33358_4551_1_56.{ec_u_1} :
    (σ : Type ec_u_1) → Add.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat ec33358_4551_1_1))) :=
  fun (σ : Type ec_u_1) ↦ @Finsupp.instAdd.{ec_u_1, 0} σ Nat ec33358_4551_1_1

@[reducible] noncomputable def ec33358_4551_1_58.{ec_u_1} :
    (σ : Type ec_u_1) → AddCommMonoid.{ec_u_1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) ↦ @AddCancelCommMonoid.toAddCommMonoid.{ec_u_1} (Multiset.{ec_u_1} σ) (@Multiset.instAddCancelCommMonoid.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_59.{ec_u_1} :
    (σ : Type ec_u_1) → AddZeroClass.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) → AddZero.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) :=
  fun (σ : Type ec_u_1) ↦ @AddZeroClass.toAddZero.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2)

@[reducible] noncomputable def ec33358_4551_1_62.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} (List.{ec_u_1} σ) (ec33358_4551_1_46.{ec_u_1} σ h)

@[reducible] noncomputable def ec33358_4551_1_63.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) (ec33358_4551_1_51.{ec_u_1} σ h)

@[reducible] noncomputable def ec33358_4551_1_64.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} (List.{ec_u_1} σ) (ec33358_4551_1_46.{ec_u_1} σ h)

@[reducible] noncomputable def ec33358_4551_1_66.{ec_u_1} :
    (σ : Type ec_u_1) → (inst : Add.{ec_u_1} (Multiset.{ec_u_1} σ)) → (inst_1 : Add.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2)) → EquivLike.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@AddEquiv.{ec_u_1, ec_u_1} (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) inst inst_1) (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) :=
  fun (σ : Type ec_u_1) ↦ @AddEquiv.instEquivLike.{ec_u_1, ec_u_1} (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2)

@[reducible] noncomputable def ec33358_4551_1_67.{ec_u_1} :
    (σ : Type ec_u_1) → (inst : AddZero.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2)) → (inst_1 : AddZero.{ec_u_1} (Multiset.{ec_u_1} σ)) → FunLike.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@AddMonoidHom.{ec_u_1, ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (Multiset.{ec_u_1} σ) inst inst_1) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) ↦ @AddMonoidHom.instFunLike.{ec_u_1, ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (Multiset.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_68.{ec_u_1} :
    (σ : Type ec_u_1) → HAdd.{ec_u_1, ec_u_1, ec_u_1} (Multiset.{ec_u_1} σ) (Multiset.{ec_u_1} σ) (Multiset.{ec_u_1} σ) → Multiset.{ec_u_1} σ → Multiset.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) ↦ @HAdd.hAdd.{ec_u_1, ec_u_1, ec_u_1} (Multiset.{ec_u_1} σ) (Multiset.{ec_u_1} σ) (Multiset.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_69.{ec_u_1} :
    (σ : Type ec_u_1) → (a b : σ) → Decidable (@Eq.{ec_u_1 + 1} σ a b) :=
  fun (σ : Type ec_u_1) (a b : σ) ↦ Classical.propDecidable (@Eq.{ec_u_1 + 1} σ a b)

@[reducible] noncomputable def ec33358_4551_1_70.{ec_u_1} :
    (σ : Type ec_u_1) → AddZero.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) :=
  fun (σ : Type ec_u_1) ↦ ec33358_4551_1_59.{ec_u_1} σ (ec33358_4551_1_54.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_71.{ec_u_1} :
    (σ : Type ec_u_1) → @AddEquiv.{ec_u_1, ec_u_1} (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Multiset.instAdd.{ec_u_1} σ) (@Finsupp.instAdd.{ec_u_1, 0} σ Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)) :=
  fun (σ : Type ec_u_1) ↦ @Multiset.toFinsupp.{ec_u_1} σ (ec33358_4551_1_69.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_72.{ec_u_1} :
    (σ : Type ec_u_1) → AddZeroClass.{ec_u_1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) ↦ @AddMonoid.toAddZeroClass.{ec_u_1} (Multiset.{ec_u_1} σ) (@AddCommMonoid.toAddMonoid.{ec_u_1} (Multiset.{ec_u_1} σ) (ec33358_4551_1_58.{ec_u_1} σ))

@[reducible] noncomputable def ec33358_4551_1_74.{ec_u_1} :
    (σ : Type ec_u_1) → AddCommMagma.{ec_u_1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) ↦ @AddCommSemigroup.toAddCommMagma.{ec_u_1} (Multiset.{ec_u_1} σ) (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} (Multiset.{ec_u_1} σ) (ec33358_4551_1_58.{ec_u_1} σ))

@[reducible] noncomputable def ec33358_4551_1_76.{ec_u_1} :
    (σ : Type ec_u_1) → EquivLike.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@AddEquiv.{ec_u_1, ec_u_1} (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (@Multiset.instAdd.{ec_u_1} σ) (ec33358_4551_1_56.{ec_u_1} σ)) (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) :=
  fun (σ : Type ec_u_1) ↦ ec33358_4551_1_66.{ec_u_1} σ (@Multiset.instAdd.{ec_u_1} σ) (ec33358_4551_1_56.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_77.{ec_u_1} :
    (σ : Type ec_u_1) → AddZero.{ec_u_1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) ↦ @AddZeroClass.toAddZero.{ec_u_1} (Multiset.{ec_u_1} σ) (ec33358_4551_1_72.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_78.{ec_u_1} :
    (σ : Type ec_u_1) → Add.{ec_u_1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) ↦ @AddCommMagma.toAdd.{ec_u_1} (Multiset.{ec_u_1} σ) (ec33358_4551_1_74.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_79.{ec_u_1} :
    (σ : Type ec_u_1) → AddZeroClass.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) :=
  fun (σ : Type ec_u_1) ↦ @AddMonoid.toAddZeroClass.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (@AddCommMonoid.toAddMonoid.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (ec33358_4551_1_55.{ec_u_1} σ))

@[reducible] noncomputable def ec33358_4551_1_80.{ec_u_1} :
    (σ : Type ec_u_1) → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) ↦ @OfNat.ofNat.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (nat_lit 0) (@Zero.toOfNat0.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (ec33358_4551_1_52.{ec_u_1} σ))

@[reducible] noncomputable def ec33358_4551_1_81.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ motive (ec33358_4551_1_80.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_83.{ec_u_1} :
    (σ : Type ec_u_1) → AddZero.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) :=
  fun (σ : Type ec_u_1) ↦ ec33358_4551_1_59.{ec_u_1} σ (ec33358_4551_1_79.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_84.{ec_u_1} :
    (σ : Type ec_u_1) → Add.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) :=
  fun (σ : Type ec_u_1) ↦ @AddCommMagma.toAdd.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (@AddCommSemigroup.toAddCommMagma.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (@AddCommMonoid.toAddCommSemigroup.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (ec33358_4551_1_55.{ec_u_1} σ)))

@[reducible] noncomputable def ec33358_4551_1_85.{ec_u_1} :
    (σ : Type ec_u_1) → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) ↦ @HAdd.hAdd.{ec_u_1, ec_u_1, ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (@instHAdd.{ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (ec33358_4551_1_56.{ec_u_1} σ))

@[reducible] noncomputable def ec33358_4551_1_86.{ec_u_1} :
    (σ : Type ec_u_1) → Multiset.{ec_u_1} σ → Multiset.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) ↦ ec33358_4551_1_68.{ec_u_1} σ (ec33358_4551_1_45.{ec_u_1} σ (ec33358_4551_1_78.{ec_u_1} σ))

@[reducible] noncomputable def ec33358_4551_1_87.{ec_u_1} :
    (σ : Type ec_u_1) → FunLike.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@AddEquiv.{ec_u_1, ec_u_1} (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (@Multiset.instAdd.{ec_u_1} σ) (ec33358_4551_1_56.{ec_u_1} σ)) (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) :=
  fun (σ : Type ec_u_1) ↦ @EquivLike.toFunLike.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@AddEquiv.{ec_u_1, ec_u_1} (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (@Multiset.instAdd.{ec_u_1} σ) (ec33358_4551_1_56.{ec_u_1} σ)) (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (ec33358_4551_1_76.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_90.{ec_u_1} :
    (σ : Type ec_u_1) → Multiset.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) ↦ @DFunLike.coe.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@AddEquiv.{ec_u_1, ec_u_1} (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (@Multiset.instAdd.{ec_u_1} σ) (ec33358_4551_1_56.{ec_u_1} σ)) (Multiset.{ec_u_1} σ) (fun (x : Multiset.{ec_u_1} σ) ↦ @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (ec33358_4551_1_87.{ec_u_1} σ) (ec33358_4551_1_71.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_91.{ec_u_1} :
    (σ : Type ec_u_1) → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) ↦ ec33358_4551_1_90.{ec_u_1} σ (@Multiset.ofList.{ec_u_1} σ (@List.nil.{ec_u_1} σ))

@[reducible] noncomputable def ec33358_4551_1_92.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ motive (ec33358_4551_1_91.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_93.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (l : List.{ec_u_1} σ) ↦ motive (ec33358_4551_1_90.{ec_u_1} σ (@Multiset.ofList.{ec_u_1} σ l))

@[reducible] noncomputable def ec33358_4551_1_94.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) (ec33358_4551_1_51.{ec_u_1} σ h) fun (s : Multiset.{ec_u_1} σ) ↦ motive (ec33358_4551_1_90.{ec_u_1} σ s)

@[reducible] noncomputable def ec33358_4551_1_95.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_64.{ec_u_1} σ h (ec33358_4551_1_93.{ec_u_1} σ motive)

@[reducible] noncomputable def ec33358_4551_1_96.{ec_u_1} :
    (σ : Type ec_u_1) → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) ↦ @DFunLike.coe.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@AddMonoidHom.{ec_u_1, ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (Multiset.{ec_u_1} σ) (ec33358_4551_1_83.{ec_u_1} σ) (ec33358_4551_1_77.{ec_u_1} σ)) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (fun (x : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) ↦ Multiset.{ec_u_1} σ) (ec33358_4551_1_67.{ec_u_1} σ (ec33358_4551_1_83.{ec_u_1} σ) (ec33358_4551_1_77.{ec_u_1} σ)) (@Finsupp.toMultiset.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_97.{ec_u_1} :
    (σ : Type ec_u_1) → Multiset.{ec_u_1} σ → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) ↦ @DFunLike.coe.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@AddEquiv.{ec_u_1, ec_u_1} (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (ec33358_4551_1_78.{ec_u_1} σ) (ec33358_4551_1_84.{ec_u_1} σ)) (Multiset.{ec_u_1} σ) (fun (x : Multiset.{ec_u_1} σ) ↦ @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (@EquivLike.toFunLike.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@AddEquiv.{ec_u_1, ec_u_1} (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (ec33358_4551_1_78.{ec_u_1} σ) (ec33358_4551_1_84.{ec_u_1} σ)) (Multiset.{ec_u_1} σ) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (ec33358_4551_1_66.{ec_u_1} σ (ec33358_4551_1_78.{ec_u_1} σ) (ec33358_4551_1_84.{ec_u_1} σ))) (ec33358_4551_1_71.{ec_u_1} σ)

@[reducible] noncomputable def ec33358_4551_1_98.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_50.{ec_u_1} σ h fun (x : σ) ↦ ec33358_4551_1_64.{ec_u_1} σ h fun (xs : List.{ec_u_1} σ) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (motive (ec33358_4551_1_90.{ec_u_1} σ (@Multiset.ofList.{ec_u_1} σ xs))) (motive (ec33358_4551_1_90.{ec_u_1} σ (@Multiset.ofList.{ec_u_1} σ (@List.cons.{ec_u_1} σ x xs))))

@[reducible] noncomputable def ec33358_4551_1_100.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_92.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_101.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_49.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_102.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_51.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_103 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_4551_1_104.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_64.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_105.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_62.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_107.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_63.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_108.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_81.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_110.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_94.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_111.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_95.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_112.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_98.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_113 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_4551_1_103 token)

@[reducible] noncomputable def ec33358_4551_1_115.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_100.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_116 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_113 token token_1

@[reducible] noncomputable def ec33358_4551_1_117.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_101.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_118.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_105.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_120.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_108.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_121.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_104.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_122.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_102.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_123.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_107.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_124.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_111.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_127.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_110.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_128.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_112.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_129 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_4551_1_116 token token_1)

@[reducible] noncomputable def ec33358_4551_1_131.{ec_u_1} :
    (σ : Type ec_u_1) → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (m : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) ↦ @DFunLike.coe.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@AddMonoidHom.{ec_u_1, ec_u_1} (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (Multiset.{ec_u_1} σ) (ec33358_4551_1_70.{ec_u_1} σ) (ec33358_4551_1_77.{ec_u_1} σ)) (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) (fun (x : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) ↦ Multiset.{ec_u_1} σ) (ec33358_4551_1_67.{ec_u_1} σ (ec33358_4551_1_70.{ec_u_1} σ) (ec33358_4551_1_77.{ec_u_1} σ)) (@Finsupp.toMultiset.{ec_u_1} σ) m

@[reducible] noncomputable def ec33358_4551_1_132.{ec_u_1} :
    (σ : Type ec_u_1) → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (m : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) ↦ ec33358_4551_1_90.{ec_u_1} σ (ec33358_4551_1_131.{ec_u_1} σ m)

@[reducible] noncomputable def ec33358_4551_1_133.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (m : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) ↦ motive (ec33358_4551_1_132.{ec_u_1} σ m)

@[reducible] noncomputable def ec33358_4551_1_134.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_118.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_135.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_117.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_137.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_121.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_138.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_120.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_140.{ec_u_1} :
    (σ : Type ec_u_1) → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (m : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) ↦ ec33358_4551_1_131.{ec_u_1} σ m

@[reducible] noncomputable def ec33358_4551_1_141.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_115.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_142.{ec_u_1} :
    (σ : Type ec_u_1) → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 :=
  fun (σ : Type ec_u_1) (m : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) ↦ ec33358_4551_1_132.{ec_u_1} σ m

@[reducible] noncomputable def ec33358_4551_1_143.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_123.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_144.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_122.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_146.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_124.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_148 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_129 token token_1 token_2

@[reducible] noncomputable def ec33358_4551_1_149.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_127.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_151.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (m : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2) ↦ ec33358_4551_1_133.{ec_u_1} σ motive m

@[reducible] noncomputable def ec33358_4551_1_152.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_128.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_157 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_4551_1_148 token token_1 token_2)

@[reducible] noncomputable def ec33358_4551_1_161.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_135.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_162.{ec_u_1} :
    (σ : Type ec_u_1) → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (s : Multiset.{ec_u_1} σ) ↦ ec33358_4551_1_48.{ec_u_1} σ s

@[reducible] noncomputable def ec33358_4551_1_163.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_138.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_164.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_143.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_165.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_141.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_166.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_144.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_168.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_134.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_169.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_137.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_171.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_146.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_172.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_152.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_173.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (s : Multiset.{ec_u_1} σ) ↦ ec33358_4551_1_164.{ec_u_1} σ h s

@[reducible] noncomputable def ec33358_4551_1_174 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_157 token token_1 token_2

@[reducible] noncomputable def ec33358_4551_1_175.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (s : Multiset.{ec_u_1} σ) ↦ motive (ec33358_4551_1_90.{ec_u_1} σ s)

@[reducible] noncomputable def ec33358_4551_1_178.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (s : Multiset.{ec_u_1} σ) ↦ OAI.NumberTheory.Transcendence.Effective.eCase (ec33358_4551_1_169.{ec_u_1} σ h fun (l : List.{ec_u_1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@Eq.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) s (@Multiset.ofList.{ec_u_1} σ l)) fun (x : @Eq.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) s (@Multiset.ofList.{ec_u_1} σ l)) ↦ ec33358_4551_1_175.{ec_u_1} σ motive s)

@[reducible] noncomputable def ec33358_4551_1_180.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_164.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_181.{ec_u_1} :
    (σ : Type ec_u_1) → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (s : Multiset.{ec_u_1} σ) ↦ ec33358_4551_1_162.{ec_u_1} σ s

@[reducible] noncomputable def ec33358_4551_1_182.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_166.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_183.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_165.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_184.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_161.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_185.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_168.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_186.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_169.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_187.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_163.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_190.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (s : Multiset.{ec_u_1} σ) ↦ ec33358_4551_1_173.{ec_u_1} σ h s

@[reducible] noncomputable def ec33358_4551_1_192.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_171.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_193.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_172.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_194.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (s : Multiset.{ec_u_1} σ) ↦ ec33358_4551_1_175.{ec_u_1} σ motive s

@[reducible] noncomputable def ec33358_4551_1_196 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_174 token token_1 token_2 token_3

@[reducible] noncomputable def ec33358_4551_1_197.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (s : Multiset.{ec_u_1} σ) ↦ ec33358_4551_1_178.{ec_u_1} σ h motive s

@[reducible] noncomputable def ec33358_4551_1_202 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_4551_1_196 token token_1 token_2 token_3)

@[reducible] noncomputable def ec33358_4551_1_205.{ec_u_1} :
    (σ : Type ec_u_1) → List.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (l : List.{ec_u_1} σ) ↦ @Multiset.ofList.{ec_u_1} σ l

@[reducible] noncomputable def ec33358_4551_1_206.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_187.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_207.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_182.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_208.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_185.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_210.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_180.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_211.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_183.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_212.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_184.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_213.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (l : List.{ec_u_1} σ) ↦ ec33358_4551_1_208.{ec_u_1} σ h l

@[reducible] noncomputable def ec33358_4551_1_215.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_192.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_217.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (s : Multiset.{ec_u_1} σ) ↦ ec33358_4551_1_194.{ec_u_1} σ motive s

@[reducible] noncomputable def ec33358_4551_1_218.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_193.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_220 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_196 token token_1 token_2 token_3

@[reducible] noncomputable def ec33358_4551_1_222 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_202 token token_1 token_2 token_3

@[reducible] noncomputable def ec33358_4551_1_223.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (l : List.{ec_u_1} σ) ↦ motive (ec33358_4551_1_90.{ec_u_1} σ (ec33358_4551_1_205.{ec_u_1} σ l))

@[reducible] noncomputable def ec33358_4551_1_225.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → Multiset.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_210.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_226.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_211.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_227.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_208.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_228.{ec_u_1} :
    (σ : Type ec_u_1) → List.{ec_u_1} σ → Multiset.{ec_u_1} σ :=
  fun (σ : Type ec_u_1) (l : List.{ec_u_1} σ) ↦ ec33358_4551_1_205.{ec_u_1} σ l

@[reducible] noncomputable def ec33358_4551_1_229.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_212.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_231.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_207.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_232.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_206.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_234.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (l : List.{ec_u_1} σ) ↦ ec33358_4551_1_223.{ec_u_1} σ motive l

@[reducible] noncomputable def ec33358_4551_1_236.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_215.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_237.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (l : List.{ec_u_1} σ) ↦ ec33358_4551_1_213.{ec_u_1} σ h l

@[reducible] noncomputable def ec33358_4551_1_238.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_218.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_240 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_222 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec33358_4551_1_242 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_4551_1_240 token token_1 token_2 token_3 token_4)

@[reducible] noncomputable def ec33358_4551_1_249.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_226.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_250.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_232.{ec_u_1} σ motive

@[reducible] noncomputable def ec33358_4551_1_251.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (Multiset.{ec_u_1} σ) :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_231.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_252.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_229.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_254.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) ↦ ec33358_4551_1_227.{ec_u_1} σ h

@[reducible] noncomputable def ec33358_4551_1_255.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_238.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_256.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (l : List.{ec_u_1} σ) ↦ ec33358_4551_1_237.{ec_u_1} σ h l

@[reducible] noncomputable def ec33358_4551_1_257.{ec_u_1} :
    (σ : Type ec_u_1) → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → List.{ec_u_1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) (l : List.{ec_u_1} σ) ↦ ec33358_4551_1_234.{ec_u_1} σ motive l

@[reducible] noncomputable def ec33358_4551_1_258.{ec_u_1} :
    (σ : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ → (@Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} σ) (motive : @Finsupp.{ec_u_1, 0} σ Nat ec33358_4551_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask) ↦ ec33358_4551_1_236.{ec_u_1} σ h motive

@[reducible] noncomputable def ec33358_4551_1_266 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_242 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec33358_4551_1_267 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_4551_1_240 token token_1 token_2 token_3 token_4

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

/-- A test in a many-sorted model using internal lists and costs. -/
def Test (M : ManySortedModel C) {F : Fam C} [∀ c, Field (F c)] [∀ c, NumberField (F c)]
    (r : M.ty (.quote Recipe)) (β : M.ty F) (xs : M.ty F.list) (h : M.R) : Prop :=
  ∃ vs, M.evalRecipe r β xs vs ∧ ∃ μ : M.Cost F, h = M.mean μ ∧
    ∀ v : M.Place F,
      (∀ z, M.lmem z vs → z ≠ 0 → M.logAbs z v ≤ μ v) ∧
      ∃ z, M.lmem z vs ∧ z ≠ 0 ∧ M.logAbs z v = μ v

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
@[reducible] noncomputable def ec27162_8072_1_2045 :
    Nat :=
  ec27162_8072_1_1664 ec27162_8072_1_1177

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


