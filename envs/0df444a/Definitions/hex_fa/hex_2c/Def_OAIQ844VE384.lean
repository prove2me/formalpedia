-- Prove2me | Definitions.hex_fa.hex_2c.Def_OAIQ844VE384
-- name    : OAIQ844VE384
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T21:52:12.173895+00:00
-- url     : https://prove2.me/theorems/fa2cc67c-7d65-571d-8b7d-3d66d088024f
-- title:
--   Definitions bundle OAIQ844VE384 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 532 declarations of OpenAI's Lean: 532 definitions. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5354`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.ec27162_8072_1_5390`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_107`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_108`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_109`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_110`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_111`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_112`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_114`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_117`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_118`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_119`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_120`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_121`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_122`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_123`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_124`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_126`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_127`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_130`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_131`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_132`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_133`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_134`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_137`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_141`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_143`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_144`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_145`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_146`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_147`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_150`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_151`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_152`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_153`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_154`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_155`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_157`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_160`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_10026_1_162` and 492 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`Transcendence_Eff_MvPolynomial`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/MvPolynomial.lean).
--
--   **Imports.** It imports the bundle `OAIQ844VE375` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE392`, `OAIQ844VE393` and `OAIQ844VE394`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Ring.Basic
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_fd.hex_43.Def_OAIQ844VE375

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
@[reducible] noncomputable def ec27162_8072_1_5354 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_5118 H B

omit g in
@[reducible] noncomputable def ec27162_8072_1_5390 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (H B : Real) ↦ ec27162_8072_1_5031 H B

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_MvPolynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instSMulR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCanonicallyOrderedAddN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instOrderedSubN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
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

@[reducible] noncomputable def ec33358_10026_1_53.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) (ec33358_10026_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h) (ec33358_10026_1_29.{ec_u_1} R h) (ec33358_10026_1_36.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_10026_1_54.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Distrib.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @instDistribOfSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_10026_1_48.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_10026_1_55.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddSemigroup.toAdd.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@AddMonoid.toAddSemigroup.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_10026_1_42.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_10026_1_58.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 :=
  fun (σ : Type ec_u_2) ↦ @HAdd.hAdd.{ec_u_2, ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (@instHAdd.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_34.{ec_u_2} σ))

@[reducible] noncomputable def ec33358_10026_1_59.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_3 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_3 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_3 :=
  fun (σ : Type ec_u_2) ↦ @HAdd.hAdd.{ec_u_2, ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_3) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_3) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_3) (@instHAdd.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_3) (ec33358_10026_1_32.{ec_u_2} σ ec33358_10026_1_2))

@[reducible] noncomputable def ec33358_10026_1_60.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddZero.toZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@AddZeroClass.toAddZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@AddMonoid.toAddZeroClass.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_10026_1_42.{ec_u_1, ec_u_2} R σ h)))

@[reducible] noncomputable def ec33358_10026_1_61.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @HMul.hMul.{max ec_u_1 ec_u_2, max ec_u_2 ec_u_1, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_10026_1_52.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_10026_1_65.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_10026_1_29.{ec_u_1} R h) (ec33358_10026_1_29.{ec_u_1} R h) (ec33358_10026_1_40.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_10026_1_37.{ec_u_1} R h) (ec33358_10026_1_41.{ec_u_1, ec_u_2} R σ h) (ec33358_10026_1_36.{ec_u_1} R h) (ec33358_10026_1_53.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @DFunLike.coe.{max (ec_u_2 + 1) (ec_u_1 + 1), ec_u_1 + 1, max (ec_u_2 + 1) (ec_u_1 + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_10026_1_29.{ec_u_1} R h) (ec33358_10026_1_29.{ec_u_1} R h) (ec33358_10026_1_40.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_10026_1_37.{ec_u_1} R h) (ec33358_10026_1_41.{ec_u_1, ec_u_2} R σ h) (ec33358_10026_1_36.{ec_u_1} R h) (ec33358_10026_1_53.{ec_u_1, ec_u_2} R σ h)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_2 ec_u_1} R R R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_10026_1_29.{ec_u_1} R h) (ec33358_10026_1_29.{ec_u_1} R h) (ec33358_10026_1_37.{ec_u_1} R h) (ec33358_10026_1_41.{ec_u_1, ec_u_2} R σ h) (ec33358_10026_1_36.{ec_u_1} R h) (ec33358_10026_1_53.{ec_u_1, ec_u_2} R σ h) (ec33358_10026_1_40.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_10026_1_66.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_65.{ec_u_1, ec_u_2} R σ h (ec33358_10026_1_33.{ec_u_1, ec_u_2} R σ h m) (ec33358_10026_1_51.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_10026_1_67.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (p : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ ec33358_10026_1_61.{ec_u_1, ec_u_2} R σ h p (ec33358_10026_1_66.{ec_u_1, ec_u_2} R σ h m)

@[reducible] noncomputable def ec33358_10026_1_74.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_10026_1_30.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_75.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_10026_1_29.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_36.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_76.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_10026_1_38.{ec_u_1} R h) (ec33358_10026_1_38.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_40.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_77.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_51.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_79 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_10026_1_80.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_10026_1_31.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_82.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_29.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_83.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_37.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_86.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_33.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_88.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) (ec33358_10026_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_53.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_90.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_41.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_91.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Distrib.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_54.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_92 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_10026_1_79 token)

@[reducible] noncomputable def ec33358_10026_1_93.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_10026_1_35.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_95.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_10026_1_29.{ec_u_1} R h) (ec33358_10026_1_29.{ec_u_1} R h) (ec33358_10026_1_40.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_10026_1_37.{ec_u_1} R h) (ec33358_10026_1_41.{ec_u_1, ec_u_2} R σ h) (ec33358_10026_1_36.{ec_u_1} R h) (ec33358_10026_1_53.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_65.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_96.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_66.{ec_u_1, ec_u_2} R σ h m

@[reducible] noncomputable def ec33358_10026_1_107.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Distrib.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_91.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_108.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_82.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_109.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_77.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_110.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_10026_1_29.{ec_u_1} R h) (ec33358_10026_1_29.{ec_u_1} R h) (ec33358_10026_1_40.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_10026_1_37.{ec_u_1} R h) (ec33358_10026_1_41.{ec_u_1, ec_u_2} R σ h) (ec33358_10026_1_36.{ec_u_1} R h) (ec33358_10026_1_53.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_95.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_111.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_86.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_112.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_96.{ec_u_1, ec_u_2} R σ h m

@[reducible] noncomputable def ec33358_10026_1_114.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m m_1 : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_110.{ec_u_1, ec_u_2} R σ h (ec33358_10026_1_111.{ec_u_1, ec_u_2} R σ h (ec33358_10026_1_58.{ec_u_2} σ m_1 m))

@[reducible] noncomputable def ec33358_10026_1_117.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_109.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_118.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_108.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_119.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_112.{ec_u_1, ec_u_2} R σ h m

@[reducible] noncomputable def ec33358_10026_1_120.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m m_1 : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_114.{ec_u_1, ec_u_2} R σ h m m_1

@[reducible] noncomputable def ec33358_10026_1_121.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m m_1 : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (r : R) ↦ ec33358_10026_1_120.{ec_u_1, ec_u_2} R σ h m m_1 r

@[reducible] noncomputable def ec33358_10026_1_122.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (r : R) ↦ ec33358_10026_1_110.{ec_u_1, ec_u_2} R σ h (ec33358_10026_1_111.{ec_u_1, ec_u_2} R σ h m) r

@[reducible] noncomputable def ec33358_10026_1_123.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → R → R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (r : R) ↦ @HMul.hMul.{ec_u_1, ec_u_1, ec_u_1} R R R (@instHMul.{ec_u_1} R (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (ec33358_10026_1_118.{ec_u_1} R h)))) r (ec33358_10026_1_117.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_10026_1_124.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_10026_1_38.{ec_u_1} R h) (ec33358_10026_1_38.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_76.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_126.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_10026_1_29.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_75.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_127.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_82.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_130.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_3 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_3 :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_59.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_10026_1_131.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_83.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_132.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_10026_1_74.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_133.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 :=
  fun (σ : Type ec_u_2) (m m_1 : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_58.{ec_u_2} σ m_1 m

@[reducible] noncomputable def ec33358_10026_1_134.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_90.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_137.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) (ec33358_10026_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_88.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_141.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m m_1 : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_86.{ec_u_1, ec_u_2} R σ h (ec33358_10026_1_133.{ec_u_2} σ m m_1)

@[reducible] noncomputable def ec33358_10026_1_143.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m m_1 : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ @DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_10026_1_127.{ec_u_1} R h) (ec33358_10026_1_127.{ec_u_1} R h) (ec33358_10026_1_124.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_10026_1_131.{ec_u_1} R h) (ec33358_10026_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_10026_1_126.{ec_u_1} R h) (ec33358_10026_1_137.{ec_u_1, ec_u_2} R σ h)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_10026_1_127.{ec_u_1} R h) (ec33358_10026_1_127.{ec_u_1} R h) (ec33358_10026_1_131.{ec_u_1} R h) (ec33358_10026_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_10026_1_126.{ec_u_1} R h) (ec33358_10026_1_137.{ec_u_1, ec_u_2} R σ h) (ec33358_10026_1_124.{ec_u_1} R h)) (ec33358_10026_1_141.{ec_u_1, ec_u_2} R σ h m m_1)

@[reducible] noncomputable def ec33358_10026_1_144.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_10026_1_29.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_126.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_145.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_131.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_146.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_10026_1_38.{ec_u_1} R h) (ec33358_10026_1_38.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_124.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_147.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_127.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_150 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_10026_1_92 token token_1

@[reducible] noncomputable def ec33358_10026_1_151.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_3 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_3 :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_130.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_10026_1_152 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_10026_1_150 token token_1)

@[reducible] noncomputable def ec33358_10026_1_153.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_10026_1_132.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_10026_1_154.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 :=
  fun (σ : Type ec_u_2) (m m_1 : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_133.{ec_u_2} σ m m_1

@[reducible] noncomputable def ec33358_10026_1_155.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_134.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_157.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) (ec33358_10026_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_137.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_160.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m m_1 : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_141.{ec_u_1, ec_u_2} R σ h m m_1

@[reducible] noncomputable def ec33358_10026_1_162.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m m_1 : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_143.{ec_u_1, ec_u_2} R σ h m m_1

@[reducible] noncomputable def ec33358_10026_1_164.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_3 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_3 :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_151.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_10026_1_166.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_10026_1_29.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_144.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_167.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_145.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_168.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_10026_1_38.{ec_u_1} R h) (ec33358_10026_1_38.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_146.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_169 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_10026_1_150 token token_1

@[reducible] noncomputable def ec33358_10026_1_172.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_147.{ec_u_1} R h

@[reducible] noncomputable def ec33358_10026_1_173.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 :=
  fun (σ : Type ec_u_2) (m m_1 : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_154.{ec_u_2} σ m m_1

@[reducible] noncomputable def ec33358_10026_1_174.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_155.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_175 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_10026_1_152 token token_1 token_2

@[reducible] noncomputable def ec33358_10026_1_176.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) (ec33358_10026_1_29.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) (ec33358_10026_1_29.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_10026_1_157.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_10026_1_178.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_10026_1_153.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_10026_1_181.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m m_1 : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_160.{ec_u_1, ec_u_2} R σ h m m_1

@[reducible] noncomputable def ec33358_10026_1_182.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m m_1 : @Finsupp.{ec_u_2, 0} σ Nat ec33358_10026_1_0) ↦ ec33358_10026_1_162.{ec_u_1, ec_u_2} R σ h m m_1

@[reducible] noncomputable def ec33358_11031_1_0 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec33358_11031_1_1 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec33358_11031_1_2 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec33358_11031_1_3 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_11031_1_1

@[reducible] noncomputable def ec33358_11031_1_4 :
    HAdd.{0, 0, 0} Nat Nat Nat → Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat

@[reducible] noncomputable def ec33358_11031_1_5 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec33358_11031_1_6 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.constNat ec33358_11031_1_5

@[reducible] noncomputable def ec33358_11031_1_7 :
    Add.{0} Nat :=
  @AddCommMagma.toAdd.{0} Nat (@AddCommSemigroup.toAddCommMagma.{0} Nat (@AddCommMonoid.toAddCommSemigroup.{0} Nat Nat.instAddCommMonoid))

@[reducible] noncomputable def ec33358_11031_1_8 :
    Zero.{0} Nat :=
  @AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))

@[reducible] noncomputable def ec33358_11031_1_9 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (@Zero.toOfNat0.{0} Nat ec33358_11031_1_8)

@[reducible] noncomputable def ec33358_11031_1_10 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.constNat ec33358_11031_1_9

@[reducible] noncomputable def ec33358_11031_1_11 :
    (Nat → Nat → Nat) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (x : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (y : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat)

@[reducible] noncomputable def ec33358_11031_1_13 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  ec33358_11031_1_11 fun (x y : Nat) ↦ ec33358_11031_1_4 (@instHAdd.{0} Nat instAddNat) x y

@[reducible] noncomputable def ec33358_11031_1_14 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  ec33358_11031_1_11 fun (x y : Nat) ↦ @HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat) x y

@[reducible] noncomputable def ec33358_11031_1_15 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_11031_1_14 OAI.NumberTheory.Transcendence.Effective.eff_nat_sub

@[reducible] noncomputable def ec33358_11031_1_16 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_11031_1_13 OAI.NumberTheory.Transcendence.Effective.eff_nat_add

@[reducible] noncomputable def ec33358_11031_1_17 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_11031_1_15

@[reducible] noncomputable def ec33358_11031_1_21 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.pair ec33358_11031_1_10 ec33358_11031_1_16

@[reducible] noncomputable def ec33358_11031_1_22 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_11031_1_21

@[reducible] noncomputable def ec33358_11031_1_34.{ec_u_1, ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (R : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} R) fun [inst : Semiring.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (M : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (AddCommMonoid.{ec_u_1} M) fun [inst_1 : AddCommMonoid.{ec_u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@Module.{ec_u_1, ec_u_1} R M inst inst_1) fun [inst_3 : @Module.{ec_u_1, ec_u_1} R M inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (S : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} S) fun [inst_4 : Semiring.{ec_u_1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (N : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (AddCommMonoid.{max ec_u_1 ec_u_2} N) fun [inst_5 : AddCommMonoid.{max ec_u_1 ec_u_2} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} N) fun [inst_6 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@Module.{ec_u_1, max ec_u_1 ec_u_2} S N inst_4 inst_5) fun [inst_7 : @Module.{ec_u_1, max ec_u_1 ec_u_2} S N inst_4 inst_5] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) fun (σ : @RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 inst_2 inst_6 σ) fun (f : @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (M → N) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, max ec_u_1 ec_u_2} M (fun (a : M) ↦ N) inst_2 fun (x : M) ↦ inst_6) (@DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) M (fun (x : M) ↦ N) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 σ) f)

@[reducible] noncomputable def ec33358_11031_1_67.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_11031_1_68.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_69.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_11031_1_71.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.decEqE.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11031_1_72.{ec_u_2} :
    (σ : Type ec_u_2) → (inst : Zero.{0} Nat) → σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat inst :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.single.{ec_u_2, 0} σ Nat

@[reducible] noncomputable def ec33358_11031_1_73.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} σ h

@[reducible] noncomputable def ec33358_11031_1_74.{ec_u_2} :
    (σ : Type ec_u_2) → (inst : Zero.{0} Nat) → FunLike.{ec_u_2 + 1, ec_u_2 + 1, 1} (@Finsupp.{ec_u_2, 0} σ Nat inst) σ Nat :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instFunLike.{ec_u_2, 0} σ Nat

@[reducible] noncomputable def ec33358_11031_1_75.{ec_u_2} :
    (σ : Type ec_u_2) → σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 :=
  fun (σ : Type ec_u_2) ↦ ec33358_11031_1_72.{ec_u_2} σ ec33358_11031_1_8

@[reducible] noncomputable def ec33358_11031_1_76.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.monomial.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_77.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Derivation.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (@AddMonoidAlgebra.commSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@AddCommMonoid.toAddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid))) (@Semiring.toModule.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@AddMonoidAlgebra.commSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid)))) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.pderiv.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_78.{ec_u_2} :
    (σ : Type ec_u_2) → AddCommMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid

@[reducible] noncomputable def ec33358_11031_1_79.{ec_u_2} :
    (σ : Type ec_u_2) → σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 :=
  fun (σ : Type ec_u_2) ↦ ec33358_11031_1_72.{ec_u_2} σ ec33358_11031_1_2

@[reducible] noncomputable def ec33358_11031_1_80.{ec_u_1} :
    (R : Type ec_u_1) → HMul.{ec_u_1, ec_u_1, ec_u_1} R R R → R → R → R :=
  fun (R : Type ec_u_1) ↦ @HMul.hMul.{ec_u_1, ec_u_1, ec_u_1} R R R

@[reducible] noncomputable def ec33358_11031_1_81.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_11031_1_68.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_11031_1_82.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → NonAssocSemiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_11031_1_68.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_11031_1_83.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_11031_1_68.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toModule.{ec_u_1} R (ec33358_11031_1_68.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_11031_1_84.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Distrib.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @instDistribOfSemiring.{ec_u_1} R (ec33358_11031_1_68.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_11031_1_85.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)

@[reducible] noncomputable def ec33358_11031_1_86.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddZeroClass.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → AddZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddZeroClass.toAddZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)

@[reducible] noncomputable def ec33358_11031_1_87.{ec_u_2} :
    (σ : Type ec_u_2) → {β : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 → Type ec_u_2} → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8) → ((x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} ((x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8) → β x) :=
  fun (σ : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8)

@[reducible] noncomputable def ec33358_11031_1_88.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddMonoid.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → AddZeroClass.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoid.toAddZeroClass.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)

@[reducible] noncomputable def ec33358_11031_1_90.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_11031_1_82.{ec_u_1} R h) (ec33358_11031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @RingHom.id.{ec_u_1} R (ec33358_11031_1_82.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_11031_1_91.{ec_u_2} :
    (σ : Type ec_u_2) → Sub.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.tsub.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid Nat.instPartialOrder Nat.instCanonicallyOrderedAdd instSubNat Nat.instOrderedSub

@[reducible] noncomputable def ec33358_11031_1_92.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddMonoidWithOne.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @AddCommMonoidWithOne.toAddMonoidWithOne.{ec_u_1} R (@NonAssocSemiring.toAddCommMonoidWithOne.{ec_u_1} R (ec33358_11031_1_82.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_11031_1_93.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_11031_1_94.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instAddMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_11031_1_95.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (σ → Nat) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} (σ → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, 0} σ (fun (a : σ) ↦ Nat) h fun (x : σ) ↦ OAI.NumberTheory.Transcendence.Effective.repNat)

@[reducible] noncomputable def ec33358_11031_1_96.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidWithOne.toAddMonoid.{ec_u_1} R (ec33358_11031_1_92.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_11031_1_100.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (@CommSemiring.toSemiring.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.commSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) h (ec33358_11031_1_78.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_11031_1_101.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → σ → Nat :=
  fun (σ : Type ec_u_2) ↦ @DFunLike.coe.{ec_u_2 + 1, ec_u_2 + 1, 1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) σ (fun (x : σ) ↦ Nat) (ec33358_11031_1_74.{ec_u_2} σ ec33358_11031_1_2)

@[reducible] noncomputable def ec33358_11031_1_102.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 → σ → Nat :=
  fun (σ : Type ec_u_2) ↦ @DFunLike.coe.{ec_u_2 + 1, ec_u_2 + 1, 1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8) σ (fun (x : σ) ↦ Nat) (ec33358_11031_1_74.{ec_u_2} σ ec33358_11031_1_8)

@[reducible] noncomputable def ec33358_11031_1_103.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)

@[reducible] noncomputable def ec33358_11031_1_104.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → SMul.{0, ec_u_1} Nat R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @NSMul.toSMul.{ec_u_1} R (@AddMonoid.toNSMul.{ec_u_1} R (ec33358_11031_1_96.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_11031_1_106.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_100.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_11031_1_108.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) (ec33358_11031_1_68.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_83.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_11031_1_109.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddSemigroup.toAdd.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@AddMonoid.toAddSemigroup.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_94.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_11031_1_111.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h) (@Semiring.toAddCommMonoid.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toModule.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_11031_1_113.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Nat → R → R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @HSMul.hSMul.{0, ec_u_1, ec_u_1} Nat R R (@instHSMul.{0, ec_u_1} Nat R (ec33358_11031_1_104.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_11031_1_114.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h) (@AddCommMonoid.toAddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_78.{ec_u_2} σ))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) h (ec33358_11031_1_68.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@AddCommMonoid.toAddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_78.{ec_u_2} σ))

@[reducible] noncomputable def ec33358_11031_1_115.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddZero.toZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_86.{ec_u_1, ec_u_2} R σ h (ec33358_11031_1_88.{ec_u_1, ec_u_2} R σ h (ec33358_11031_1_94.{ec_u_1, ec_u_2} R σ h)))

@[reducible] noncomputable def ec33358_11031_1_116.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_86.{ec_u_1, ec_u_2} R σ h (ec33358_11031_1_88.{ec_u_1, ec_u_2} R σ h (@AddCommMonoid.toAddMonoid.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h)))

@[reducible] noncomputable def ec33358_11031_1_117.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 :=
  fun (σ : Type ec_u_2) ↦ @HSub.hSub.{ec_u_2, ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8) (@instHSub.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8) (ec33358_11031_1_91.{ec_u_2} σ))

@[reducible] noncomputable def ec33358_11031_1_118.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 :=
  fun (σ : Type ec_u_2) ↦ @HSub.hSub.{ec_u_2, ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (@instHSub.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_91.{ec_u_2} σ))

@[reducible] noncomputable def ec33358_11031_1_122.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_86.{ec_u_1, ec_u_2} R σ h (ec33358_11031_1_88.{ec_u_1, ec_u_2} R σ h (@AddMonoidWithOne.toAddMonoid.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@AddCommMonoidWithOne.toAddMonoidWithOne.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@NonAssocSemiring.toAddCommMonoidWithOne.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toNonAssocSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h))))))

@[reducible] noncomputable def ec33358_11031_1_127.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → FunLike.{(max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_2) + 1} (@Derivation.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_11031_1_100.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_114.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_111.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Derivation.instFunLike.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_11031_1_100.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_114.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_111.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_11031_1_131.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_90.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_81.{ec_u_1} R h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_83.{ec_u_1} R h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @DFunLike.coe.{max (ec_u_2 + 1) (ec_u_1 + 1), ec_u_1 + 1, max (ec_u_2 + 1) (ec_u_1 + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_90.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_81.{ec_u_1} R h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_83.{ec_u_1} R h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_2 ec_u_1} R R R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_81.{ec_u_1} R h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_83.{ec_u_1} R h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_90.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_11031_1_132.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Derivation.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_11031_1_100.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_114.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_111.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @DFunLike.coe.{max (ec_u_1 + 1) (ec_u_2 + 1), max (ec_u_1 + 1) (ec_u_2 + 1), max (ec_u_1 + 1) (ec_u_2 + 1)} (@Derivation.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_11031_1_100.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_114.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_111.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (fun (x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_127.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_11031_1_135.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_81.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_136.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_11031_1_69.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_139.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Nat → R → R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_113.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_140.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_68.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_143.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_11031_1_67.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_144.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_11031_1_71.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11031_1_145.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → NonAssocSemiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_82.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_146.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_11031_1_73.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11031_1_147.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_11031_1_68.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_83.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_149 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_11031_1_150.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_11031_1_82.{ec_u_1} R h) (ec33358_11031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_90.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_151.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_153.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Derivation.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (@AddMonoidAlgebra.commSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@AddCommMonoid.toAddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid))) (@Semiring.toModule.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@AddMonoidAlgebra.commSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid)))) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_77.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_154.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_115.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_155.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_116.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_156.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) (ec33358_11031_1_68.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_157.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_90.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_81.{ec_u_1} R h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_83.{ec_u_1} R h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_131.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_158.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h) (@AddCommMonoid.toAddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_78.{ec_u_2} σ))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_114.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_159.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → FunLike.{(max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_2) + 1} (@Derivation.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_11031_1_100.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_114.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_111.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_127.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_160.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_103.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_161.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Derivation.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_11031_1_100.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_114.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_111.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_132.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_163.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_109.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_164 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_11031_1_149 token)

@[reducible] noncomputable def ec33358_11031_1_165.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_11031_1_85.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_166.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_122.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_167.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_76.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_168.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h) (@Semiring.toAddCommMonoid.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_111.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_169.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (@CommSemiring.toSemiring.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_100.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_177.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_11031_1_82.{ec_u_1} R h) (ec33358_11031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_150.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_178 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11031_1_164 token token_1

@[reducible] noncomputable def ec33358_11031_1_179.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_135.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_180.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_11031_1_143.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_181.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → NonAssocSemiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_145.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_182.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_140.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_183.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_11031_1_144.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11031_1_185.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Nat → R → R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_139.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_190.{ec_u_2} :
    (σ : Type ec_u_2) → σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 :=
  fun (σ : Type ec_u_2) (i : σ) ↦ ec33358_11031_1_75.{ec_u_2} σ i

@[reducible] noncomputable def ec33358_11031_1_191.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_11031_1_68.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_147.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_192.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_11031_1_136.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_193.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_167.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_194.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (@CommSemiring.toSemiring.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_169.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_196.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 :=
  fun (σ : Type ec_u_2) (i : σ) ↦ ec33358_11031_1_79.{ec_u_2} σ i ec33358_11031_1_5

@[reducible] noncomputable def ec33358_11031_1_197.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_163.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_198 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_11031_1_178 token token_1)

@[reducible] noncomputable def ec33358_11031_1_199.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_166.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_200.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h) (@Semiring.toAddCommMonoid.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_168.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_201.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_160.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_204.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → FunLike.{(max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_2) + 1} (@Derivation.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_11031_1_100.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_114.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_111.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_159.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_205.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) (ec33358_11031_1_68.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_156.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_206.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_11031_1_165.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_207.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_154.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_208.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_151.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_209.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_90.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_81.{ec_u_1} R h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_83.{ec_u_1} R h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_157.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_210.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h) (@AddCommMonoid.toAddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_78.{ec_u_2} σ))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_158.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_211.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (i : σ) ↦ ec33358_11031_1_146.{ec_u_2} σ h i

@[reducible] noncomputable def ec33358_11031_1_212.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_155.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_213.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Derivation.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (@AddMonoidAlgebra.commSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@AddCommMonoid.toAddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid))) (@Semiring.toModule.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@AddMonoidAlgebra.commSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid)))) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) ↦ ec33358_11031_1_153.{ec_u_1, ec_u_2} R σ h i

@[reducible] noncomputable def ec33358_11031_1_219.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) ↦ ec33358_11031_1_161.{ec_u_1, ec_u_2} R σ h (ec33358_11031_1_213.{ec_u_1, ec_u_2} R σ h i)

@[reducible] noncomputable def ec33358_11031_1_226.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_11031_1_180.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_227.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Nat → R → R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_185.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_229.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_179.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_230.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_11031_1_183.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11031_1_232.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_182.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_234 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11031_1_178 token token_1

@[reducible] noncomputable def ec33358_11031_1_236.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → NonAssocSemiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_181.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_237.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_11031_1_68.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_191.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_239.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_11031_1_192.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_240.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 :=
  fun (σ : Type ec_u_2) (i : σ) ↦ ec33358_11031_1_196.{ec_u_2} σ i

@[reducible] noncomputable def ec33358_11031_1_241.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_11031_1_82.{ec_u_1} R h) (ec33358_11031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_177.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_242.{ec_u_2} :
    (σ : Type ec_u_2) → σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 :=
  fun (σ : Type ec_u_2) (i : σ) ↦ ec33358_11031_1_190.{ec_u_2} σ i

@[reducible] noncomputable def ec33358_11031_1_243.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_193.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_244.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_197.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_245.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_212.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_248.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_208.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_249.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) (ec33358_11031_1_68.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_205.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_250.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (@CommSemiring.toSemiring.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_194.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_252 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11031_1_198 token token_1 token_2

@[reducible] noncomputable def ec33358_11031_1_253.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_207.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_254.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_90.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_81.{ec_u_1} R h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_83.{ec_u_1} R h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_209.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_255.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_11031_1_206.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_257.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h) (@AddCommMonoid.toAddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_78.{ec_u_2} σ))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_210.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_258.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → FunLike.{(max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_2) + 1} (@Derivation.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_11031_1_100.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_114.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_111.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_204.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_259.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_199.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_260.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_201.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_261.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (i : σ) ↦ ec33358_11031_1_211.{ec_u_2} σ h i

@[reducible] noncomputable def ec33358_11031_1_262.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h) (@Semiring.toAddCommMonoid.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_200.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_263 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_11031_1_252 token token_1 token_2)

@[reducible] noncomputable def ec33358_11031_1_265.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) ↦ ec33358_11031_1_219.{ec_u_1, ec_u_2} R σ h i

@[reducible] noncomputable def ec33358_11031_1_269.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Derivation.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (@AddMonoidAlgebra.commSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@AddCommMonoid.toAddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid))) (@Semiring.toModule.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@AddMonoidAlgebra.commSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid)))) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) ↦ ec33358_11031_1_213.{ec_u_1, ec_u_2} R σ h i

@[reducible] noncomputable def ec33358_11031_1_283.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → NonAssocSemiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_236.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_284.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_243.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_285.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (@CommSemiring.toSemiring.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_250.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_286.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h) (@AddCommMonoid.toAddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_78.{ec_u_2} σ))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_257.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_287.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) (ec33358_11031_1_68.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_249.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_288.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_248.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_289.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → Nat :=
  fun (σ : Type ec_u_2) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_101.{ec_u_2} σ m i

@[reducible] noncomputable def ec33358_11031_1_290.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_68.{ec_u_1} R h) (ec33358_11031_1_90.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_81.{ec_u_1} R h) (ec33358_11031_1_93.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_83.{ec_u_1} R h) (ec33358_11031_1_108.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_254.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_291.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h) (@Semiring.toAddCommMonoid.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_262.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_293.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → CommSemiring.{ec_u_1} R → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ @Nat.cast.{ec_u_1} R (@AddMonoidWithOne.toNatCast.{ec_u_1} R (ec33358_11031_1_92.{ec_u_1} R h)) (ec33358_11031_1_289.{ec_u_2} σ i m)

@[reducible] noncomputable def ec33358_11031_1_294.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_290.{ec_u_1, ec_u_2} R σ h (ec33358_11031_1_284.{ec_u_1, ec_u_2} R σ h (ec33358_11031_1_118.{ec_u_2} σ m (ec33358_11031_1_240.{ec_u_2} σ i)))

@[reducible] noncomputable def ec33358_11031_1_297.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → NonAssocSemiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_283.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_298.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (@CommSemiring.toSemiring.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_285.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_299.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_288.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_300.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → Nat :=
  fun (σ : Type ec_u_2) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_289.{ec_u_2} σ i m

@[reducible] noncomputable def ec33358_11031_1_301.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h) (@Semiring.toAddCommMonoid.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_106.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_291.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_302.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) (ec33358_11031_1_68.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_287.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_303.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h) (@AddCommMonoid.toAddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_78.{ec_u_2} σ))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_286.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_304.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → CommSemiring.{ec_u_1} R → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_293.{ec_u_1, ec_u_2} R σ h i m

@[reducible] noncomputable def ec33358_11031_1_305.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_294.{ec_u_1, ec_u_2} R σ h i m

@[reducible] noncomputable def ec33358_11031_1_306.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → CommSemiring.{ec_u_1} R → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (r : R) ↦ ec33358_11031_1_227.{ec_u_1} R h (ec33358_11031_1_300.{ec_u_2} σ i m) r

@[reducible] noncomputable def ec33358_11031_1_307.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (r : R) ↦ ec33358_11031_1_290.{ec_u_1, ec_u_2} R σ h (ec33358_11031_1_284.{ec_u_1, ec_u_2} R σ h m) r

@[reducible] noncomputable def ec33358_11031_1_308.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (r : R) ↦ ec33358_11031_1_305.{ec_u_1, ec_u_2} R σ h i m (ec33358_11031_1_306.{ec_u_1, ec_u_2} R σ h i m r)

@[reducible] noncomputable def ec33358_11031_1_309.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → CommSemiring.{ec_u_1} R → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (r : R) ↦ ec33358_11031_1_80.{ec_u_1} R (@instHMul.{ec_u_1} R (@Distrib.toMul.{ec_u_1} R (ec33358_11031_1_84.{ec_u_1} R h))) r (ec33358_11031_1_304.{ec_u_1, ec_u_2} R σ h i m)

@[reducible] noncomputable def ec33358_11031_1_312.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_11031_1_68.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_237.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_313.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_11031_1_239.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_314.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_229.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_315.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_117.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11031_1_316.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_11031_1_230.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11031_1_317.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 :=
  fun (σ : Type ec_u_2) (i : σ) ↦ ec33358_11031_1_240.{ec_u_2} σ i

@[reducible] noncomputable def ec33358_11031_1_318.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_11031_1_82.{ec_u_1} R h) (ec33358_11031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_241.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_319.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_232.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_321.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → σ → Nat :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_102.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11031_1_322.{ec_u_2} :
    (σ : Type ec_u_2) → σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 :=
  fun (σ : Type ec_u_2) (i : σ) ↦ ec33358_11031_1_242.{ec_u_2} σ i

@[reducible] noncomputable def ec33358_11031_1_324.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → Nat :=
  fun (σ : Type ec_u_2) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_101.{ec_u_2} σ m i

@[reducible] noncomputable def ec33358_11031_1_326.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (i : σ) ↦ ec33358_11031_1_261.{ec_u_2} σ h i

@[reducible] noncomputable def ec33358_11031_1_329 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11031_1_263 token token_1 token_2

@[reducible] noncomputable def ec33358_11031_1_330.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) (ec33358_11031_1_68.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_249.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_336 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11031_1_252 token token_1 token_2

@[reducible] noncomputable def ec33358_11031_1_337.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_248.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_338.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_0 (ec33358_11031_1_324.{ec_u_2} σ i m)

@[reducible] noncomputable def ec33358_11031_1_342.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 :=
  fun (σ : Type ec_u_2) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_118.{ec_u_2} σ m (ec33358_11031_1_317.{ec_u_2} σ i)

@[reducible] noncomputable def ec33358_11031_1_343.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → CommSemiring.{ec_u_1} R → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_227.{ec_u_1} R h (ec33358_11031_1_324.{ec_u_2} σ i m)

@[reducible] noncomputable def ec33358_11031_1_345.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_243.{ec_u_1, ec_u_2} R σ h (ec33358_11031_1_342.{ec_u_2} σ i m)

@[reducible] noncomputable def ec33358_11031_1_347.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ @DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_11031_1_319.{ec_u_1} R h) (ec33358_11031_1_319.{ec_u_1} R h) (ec33358_11031_1_318.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_314.{ec_u_1} R h) (ec33358_11031_1_337.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_312.{ec_u_1} R h) (ec33358_11031_1_330.{ec_u_1, ec_u_2} R σ h)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_11031_1_319.{ec_u_1} R h) (ec33358_11031_1_319.{ec_u_1} R h) (ec33358_11031_1_314.{ec_u_1} R h) (ec33358_11031_1_337.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_312.{ec_u_1} R h) (ec33358_11031_1_330.{ec_u_1, ec_u_2} R σ h) (ec33358_11031_1_318.{ec_u_1} R h)) (ec33358_11031_1_345.{ec_u_1, ec_u_2} R σ h i m)

@[reducible] noncomputable def ec33358_11031_1_348.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_315.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11031_1_349.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_11031_1_68.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_312.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_351.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_11031_1_313.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_352.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_319.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_353.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 :=
  fun (σ : Type ec_u_2) (i : σ) ↦ ec33358_11031_1_317.{ec_u_2} σ i

@[reducible] noncomputable def ec33358_11031_1_355.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_11031_1_316.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11031_1_356.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_314.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_357.{ec_u_2} :
    (σ : Type ec_u_2) → σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 :=
  fun (σ : Type ec_u_2) (i : σ) ↦ ec33358_11031_1_322.{ec_u_2} σ i

@[reducible] noncomputable def ec33358_11031_1_358.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_11031_1_82.{ec_u_1} R h) (ec33358_11031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_318.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_359.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → σ → Nat :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_321.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11031_1_361.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (i : σ) ↦ ec33358_11031_1_326.{ec_u_2} σ h i

@[reducible] noncomputable def ec33358_11031_1_363.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_11031_1_351.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_11031_1_365.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 :=
  fun (σ : Type ec_u_2) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_342.{ec_u_2} σ i m

@[reducible] noncomputable def ec33358_11031_1_366.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_338.{ec_u_2} σ i m

@[reducible] noncomputable def ec33358_11031_1_368 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11031_1_336 token token_1 token_2

@[reducible] noncomputable def ec33358_11031_1_369.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_337.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_370.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) (ec33358_11031_1_68.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_330.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_375 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11031_1_329 token token_1 token_2 token_3

@[reducible] noncomputable def ec33358_11031_1_376.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_347.{ec_u_1, ec_u_2} R σ h i m

@[reducible] noncomputable def ec33358_11031_1_379.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_345.{ec_u_1, ec_u_2} R σ h i m

@[reducible] noncomputable def ec33358_11031_1_380.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → CommSemiring.{ec_u_1} R → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_343.{ec_u_1, ec_u_2} R σ h i m

@[reducible] noncomputable def ec33358_11031_1_382 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_11031_1_375 token token_1 token_2 token_3)

@[reducible] noncomputable def ec33358_11031_1_384.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → CommSemiring.{ec_u_1} R → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (r : R) ↦ ec33358_11031_1_380.{ec_u_1, ec_u_2} R σ h i m r

@[reducible] noncomputable def ec33358_11031_1_387.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (r : R) ↦ ec33358_11031_1_351.{ec_u_1} R h_1 (ec33358_11031_1_384.{ec_u_1, ec_u_2} R σ h i m r)

@[reducible] noncomputable def ec33358_11031_1_391.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_352.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_392.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 :=
  fun (σ : Type ec_u_2) (i : σ) ↦ ec33358_11031_1_353.{ec_u_2} σ i

@[reducible] noncomputable def ec33358_11031_1_393.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_348.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11031_1_396.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → σ → Nat :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_359.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11031_1_398.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_11031_1_355.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11031_1_399.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (ec33358_11031_1_82.{ec_u_1} R h) (ec33358_11031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_358.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_400.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_356.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_401.{ec_u_2} :
    (σ : Type ec_u_2) → σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_8 :=
  fun (σ : Type ec_u_2) (i : σ) ↦ ec33358_11031_1_357.{ec_u_2} σ i

@[reducible] noncomputable def ec33358_11031_1_402.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_11031_1_68.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_349.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11031_1_405.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_366.{ec_u_2} σ i m

@[reducible] noncomputable def ec33358_11031_1_406.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_369.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_407.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) (ec33358_11031_1_68.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (ec33358_11031_1_68.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11031_1_370.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11031_1_409.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (i : σ) ↦ ec33358_11031_1_361.{ec_u_2} σ h i

@[reducible] noncomputable def ec33358_11031_1_410.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_11031_1_363.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_11031_1_413.{ec_u_2} :
    (σ : Type ec_u_2) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 :=
  fun (σ : Type ec_u_2) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_365.{ec_u_2} σ i m

@[reducible] noncomputable def ec33358_11031_1_414 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11031_1_368 token token_1 token_2

@[reducible] noncomputable def ec33358_11031_1_417 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11031_1_375 token token_1 token_2 token_3

@[reducible] noncomputable def ec33358_11031_1_419.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_376.{ec_u_1, ec_u_2} R σ h i m

@[reducible] noncomputable def ec33358_11031_1_421.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) ↦ ec33358_11031_1_379.{ec_u_1, ec_u_2} R σ h i m

@[reducible] noncomputable def ec33358_11031_1_422 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 token_4 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11031_1_382 token token_1 token_2 token_3 token_4

@[reducible] noncomputable def ec33358_11031_1_424.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → CommSemiring.{ec_u_1} R → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → R :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (r : R) ↦ ec33358_11031_1_384.{ec_u_1, ec_u_2} R σ h i m r

@[reducible] noncomputable def ec33358_11031_1_428.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2 → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (i : σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11031_1_2) (r : R) ↦ ec33358_11031_1_387.{ec_u_1, ec_u_2} R σ h h_1 i m r

@[reducible] noncomputable def ec33358_11306_1_0 :
    Prop → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Prop OAI.NumberTheory.Transcendence.Effective.repProp

@[reducible] noncomputable def ec33358_11306_1_1 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_11306_1_2 :
    LE.{0} Nat :=
  @Preorder.toLE.{0} Nat Nat.instPreorder

@[reducible] noncomputable def ec33358_11306_1_4 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec33358_11306_1_5 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec33358_11306_1_6 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_11306_1_4

@[reducible] noncomputable def ec33358_11306_1_7 :
    HAdd.{0, 0, 0} Nat Nat Nat → Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat

@[reducible] noncomputable def ec33358_11306_1_10 :
    Add.{0} Nat :=
  @AddCommMagma.toAdd.{0} Nat (@AddCommSemigroup.toAddCommMagma.{0} Nat (@AddCommMonoid.toAddCommSemigroup.{0} Nat Nat.instAddCommMonoid))

@[reducible] noncomputable def ec33358_11306_1_11 :
    Zero.{0} Nat :=
  @AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))

@[reducible] noncomputable def ec33358_11306_1_12 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (@Zero.toOfNat0.{0} Nat ec33358_11306_1_11)

@[reducible] noncomputable def ec33358_11306_1_13 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.constNat ec33358_11306_1_12

@[reducible] noncomputable def ec33358_11306_1_14.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} (Option.{ec_u_2} α) (@OAI.NumberTheory.Transcendence.Effective.repOption.{ec_u_2} α inst) (@Option.none.{ec_u_2} α)

@[reducible] noncomputable def ec33358_11306_1_15 :
    Nat → Nat → Nat :=
  fun (x1 x2 : Nat) ↦ ec33358_11306_1_7 (@instHAdd.{0} Nat ec33358_11306_1_10) x1 x2

@[reducible] noncomputable def ec33358_11306_1_16 :
    (Nat → Nat → Nat) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (x : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (y : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat)

@[reducible] noncomputable def ec33358_11306_1_17.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_11306_1_14.{ec_u_2} OAI.NumberTheory.Transcendence.Effective.can_none.{ec_u_2}

@[reducible] noncomputable def ec33358_11306_1_18.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_11306_1_17.{ec_u_2}

@[reducible] noncomputable def ec33358_11306_1_21.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} (α → Option.{ec_u_2} α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, ec_u_2} α (fun (val : α) ↦ Option.{ec_u_2} α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repOption.{ec_u_2} α inst) (@Option.some.{ec_u_2} α)

@[reducible] noncomputable def ec33358_11306_1_22 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → Nat → Prop) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (x : Nat) ↦ Nat → Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (y : Nat) ↦ Prop) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repProp) fun (x y : Nat) ↦ @LE.le.{0} Nat instLENat x y

@[reducible] noncomputable def ec33358_11306_1_23.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_11306_1_21.{ec_u_2} OAI.NumberTheory.Transcendence.Effective.can_some.{ec_u_2}

@[reducible] noncomputable def ec33358_11306_1_24 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_11306_1_22 OAI.NumberTheory.Transcendence.Effective.eff_nat_le

@[reducible] noncomputable def ec33358_11306_1_25 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_11306_1_24

@[reducible] noncomputable def ec33358_11306_1_26 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  ec33358_11306_1_16 fun (x y : Nat) ↦ @HSub.hSub.{0, 0, 0} Nat Nat Nat (@instHSub.{0} Nat instSubNat) x y

@[reducible] noncomputable def ec33358_11306_1_27 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  ec33358_11306_1_16 fun (x y : Nat) ↦ ec33358_11306_1_7 (@instHAdd.{0} Nat instAddNat) x y

@[reducible] noncomputable def ec33358_11306_1_28 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_11306_1_27 OAI.NumberTheory.Transcendence.Effective.eff_nat_add

@[reducible] noncomputable def ec33358_11306_1_29 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_11306_1_26 OAI.NumberTheory.Transcendence.Effective.eff_nat_sub

@[reducible] noncomputable def ec33358_11306_1_30 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_11306_1_29

@[reducible] noncomputable def ec33358_11306_1_31 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.pair ec33358_11306_1_13 ec33358_11306_1_28

@[reducible] noncomputable def ec33358_11306_1_32.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} Prop fun (p : Prop) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} (Decidable p) fun [inst_1 : Decidable p] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec33358_11306_1_0 p) (@OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} (α → α → α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, ec_u_2} α (fun (x : α) ↦ α → α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, ec_u_2} α (fun (y : α) ↦ α) inst fun (x : α) ↦ inst) fun (x y : α) ↦ @ite.{ec_u_2 + 1} α p inst_1 x y)

@[reducible] noncomputable def ec33358_11306_1_33 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_11306_1_31

@[reducible] noncomputable def ec33358_11306_1_34.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_11306_1_32.{ec_u_2} OAI.NumberTheory.Transcendence.Effective.can_ite.{ec_u_2}

@[reducible] noncomputable def ec33358_11306_1_68.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.decEqE.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11306_1_69.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11306_1_70.{ec_u_2} :
    (σ : Type ec_u_2) → (inst : Zero.{0} Nat) → LE.{0} Nat → LE.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat inst) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instLE.{ec_u_2, 0} σ Nat

@[reducible] noncomputable def ec33358_11306_1_71.{ec_u_2} :
    (σ : Type ec_u_2) → AddCommMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid

@[reducible] noncomputable def ec33358_11306_1_72.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.divMonomial.{ec_u_2, ec_u_1} σ R h

@[reducible] noncomputable def ec33358_11306_1_73.{ec_u_2} :
    (σ : Type ec_u_2) → AddZeroClass.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat ec33358_11306_1_1))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAddZeroClass.{ec_u_2, 0} σ Nat ec33358_11306_1_1

@[reducible] noncomputable def ec33358_11306_1_74.{ec_u_2} :
    (σ : Type ec_u_2) → {β : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11 → Type ec_u_2} → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11) → ((x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} ((x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11) → β x) :=
  fun (σ : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11)

@[reducible] noncomputable def ec33358_11306_1_75.{ec_u_2} :
    (σ : Type ec_u_2) → LE.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11) :=
  fun (σ : Type ec_u_2) ↦ ec33358_11306_1_70.{ec_u_2} σ ec33358_11306_1_11 ec33358_11306_1_2

@[reducible] noncomputable def ec33358_11306_1_76.{ec_u_2} :
    (σ : Type ec_u_2) → PartialOrder.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.partialorder.{ec_u_2, 0} σ Nat ec33358_11306_1_5 Nat.instPartialOrder

@[reducible] noncomputable def ec33358_11306_1_77.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) ↦ @Option.some.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)

@[reducible] noncomputable def ec33358_11306_1_78.{ec_u_2} :
    (σ : Type ec_u_2) → LE.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) ↦ ec33358_11306_1_70.{ec_u_2} σ ec33358_11306_1_5 instLENat

@[reducible] noncomputable def ec33358_11306_1_79.{ec_u_2} :
    (σ : Type ec_u_2) → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) ↦ @Option.none.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)

@[reducible] noncomputable def ec33358_11306_1_80.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_11306_1_69.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_11306_1_81.{ec_u_2} :
    (σ : Type ec_u_2) → Add.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → HAdd.{ec_u_2, ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) ↦ @instHAdd.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)

@[reducible] noncomputable def ec33358_11306_1_82.{ec_u_2} :
    (σ : Type ec_u_2) → (c : Prop) → Decidable c → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) ↦ @ite.{ec_u_2 + 1} (Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5))

@[reducible] noncomputable def ec33358_11306_1_83.{ec_u_2} :
    (σ : Type ec_u_2) → {β : Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → Type ec_u_2} → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)) → ((x : Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} ((x : Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)) → β x) :=
  fun (σ : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, ec_u_2} (Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5))

@[reducible] noncomputable def ec33358_11306_1_85.{ec_u_2} :
    (σ : Type ec_u_2) → @DecidableLE.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) (@Finsupp.instLE.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) (@Preorder.toLE.{0} Nat (@PartialOrder.toPreorder.{0} Nat Nat.instPartialOrder))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.decidableLE.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid Nat.instPartialOrder Nat.instCanonicallyOrderedAdd Nat.decLe

@[reducible] noncomputable def ec33358_11306_1_87.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Zero.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_11306_1_69.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_11306_1_89.{ec_u_2} :
    (σ : Type ec_u_2) → Sub.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.tsub.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid Nat.instPartialOrder Nat.instCanonicallyOrderedAdd instSubNat Nat.instOrderedSub

@[reducible] noncomputable def ec33358_11306_1_90.{ec_u_2} :
    (σ : Type ec_u_2) → AddCommSemigroup.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) ↦ @AddCommMonoid.toAddCommSemigroup.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_71.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_11306_1_91.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_69.{ec_u_1} R h) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_11306_1_69.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.coeff.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_69.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_11306_1_92.{ec_u_2} :
    (σ : Type ec_u_2) → AddZero.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) ↦ @AddZeroClass.toAddZero.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_73.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_11306_1_93.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (inst : Zero.{ec_u_1} R) → (f : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → (l : @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R inst) → @Set.InjOn.{ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) f (@Set.preimage.{ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) f (@SetLike.coe.{ec_u_2, ec_u_2} (Finset.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finset.instSetLike.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)) (@Finsupp.support.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R inst l))) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R inst :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) ↦ @Finsupp.comapDomain.{ec_u_2, ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R

@[reducible] noncomputable def ec33358_11306_1_98.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Zero.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @AddZero.toZero.{ec_u_1} R (@AddZeroClass.toAddZero.{ec_u_1} R (@AddMonoid.toAddZeroClass.{ec_u_1} R (@AddCommMonoid.toAddMonoid.{ec_u_1} R (ec33358_11306_1_80.{ec_u_1} R h))))

@[reducible] noncomputable def ec33358_11306_1_99.{ec_u_2} :
    (σ : Type ec_u_2) → HAdd.{ec_u_2, ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) ↦ @HAdd.hAdd.{ec_u_2, ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)

@[reducible] noncomputable def ec33358_11306_1_100.{ec_u_2} :
    (σ : Type ec_u_2) → Zero.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) ↦ @AddZero.toZero.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_92.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_11306_1_101.{ec_u_2} :
    (σ : Type ec_u_2) → AddCommMagma.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) ↦ @AddCommSemigroup.toAddCommMagma.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_90.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_11306_1_107.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h) → Finset.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Finsupp.support.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_11306_1_108.{ec_u_2} :
    (σ : Type ec_u_2) → Add.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) ↦ @AddCommMagma.toAdd.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_101.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_11306_1_113.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) ↦ ec33358_11306_1_99.{ec_u_2} σ (ec33358_11306_1_81.{ec_u_2} σ (@Finsupp.instAdd.{ec_u_2, 0} σ Nat ec33358_11306_1_1))

@[reducible] noncomputable def ec33358_11306_1_114.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (f : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → (l : @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h)) → @Set.InjOn.{ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) f (@Set.preimage.{ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) f (@SetLike.coe.{ec_u_2, ec_u_2} (Finset.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finset.instSetLike.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)) (@Finsupp.support.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h) l))) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11306_1_93.{ec_u_1, ec_u_2} R σ (ec33358_11306_1_98.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_11306_1_116.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) ↦ @HSub.hSub.{ec_u_2, ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@instHSub.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_89.{ec_u_2} σ))

@[reducible] noncomputable def ec33358_11306_1_117.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11 :=
  fun (σ : Type ec_u_2) ↦ @HSub.hSub.{ec_u_2, ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11) (@instHSub.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11) (ec33358_11306_1_89.{ec_u_2} σ))

@[reducible] noncomputable def ec33358_11306_1_120.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) ↦ ec33358_11306_1_99.{ec_u_2} σ (ec33358_11306_1_81.{ec_u_2} σ (ec33358_11306_1_108.{ec_u_2} σ))

@[reducible] noncomputable def ec33358_11306_1_132.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_11306_1_68.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11306_1_133.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Zero.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11306_1_87.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11306_1_136 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_11306_1_137.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11306_1_69.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11306_1_139 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_11306_1_136 token)

@[reducible] noncomputable def ec33358_11306_1_140.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (f : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → (l : @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h)) → @Set.InjOn.{ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) f (@Set.preimage.{ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) f (@SetLike.coe.{ec_u_2, ec_u_2} (Finset.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finset.instSetLike.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)) (@Finsupp.support.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h) l))) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11306_1_114.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11306_1_141.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h) → Finset.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11306_1_107.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11306_1_142.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_11306_1_69.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (p : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ ec33358_11306_1_91.{ec_u_1, ec_u_2} R σ h p

@[reducible] noncomputable def ec33358_11306_1_143.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (p : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ ec33358_11306_1_72.{ec_u_1, ec_u_2} R σ h p

@[reducible] noncomputable def ec33358_11306_1_151.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11306_1_137.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11306_1_153.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_120.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11306_1_158.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_11306_1_132.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11306_1_161 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11306_1_139 token token_1

@[reducible] noncomputable def ec33358_11306_1_162.{ec_u_2} :
    (σ : Type ec_u_2) → (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → (b : @Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) → Decidable (@LE.le.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) (@Finsupp.instLE.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) (@Preorder.toLE.{0} Nat (@PartialOrder.toPreorder.{0} Nat Nat.instPartialOrder))) m b) :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_85.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11306_1_163.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_113.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11306_1_164.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Zero.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11306_1_133.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11306_1_168.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h) → Finset.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11306_1_141.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11306_1_170 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_11306_1_161 token token_1)

@[reducible] noncomputable def ec33358_11306_1_171.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_11306_1_69.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (p : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ ec33358_11306_1_142.{ec_u_1, ec_u_2} R σ h p

@[reducible] noncomputable def ec33358_11306_1_178.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_163.{ec_u_2} σ m x

@[reducible] noncomputable def ec33358_11306_1_179.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → (l : @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h)) → @Set.InjOn.{ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_178.{ec_u_2} σ m) (@Set.preimage.{ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_178.{ec_u_2} σ m) (@SetLike.coe.{ec_u_2, ec_u_2} (Finset.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finset.instSetLike.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)) (@Finsupp.support.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h) l))) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_140.{ec_u_1, ec_u_2} R σ h (ec33358_11306_1_178.{ec_u_2} σ m)

@[reducible] noncomputable def ec33358_11306_1_182.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (m e : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_82.{ec_u_2} σ (@LE.le.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_78.{ec_u_2} σ) m e) (ec33358_11306_1_162.{ec_u_2} σ m e) (ec33358_11306_1_77.{ec_u_2} σ (ec33358_11306_1_116.{ec_u_2} σ e m)) (ec33358_11306_1_79.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_11306_1_187.{ec_u_2} :
    (σ : Type ec_u_2) → (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → (b : @Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) → Decidable (@LE.le.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) (@Finsupp.instLE.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) (@Preorder.toLE.{0} Nat (@PartialOrder.toPreorder.{0} Nat Nat.instPartialOrder))) m b) :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_162.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11306_1_196.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_163.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11306_1_197.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_178.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11306_1_199.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11306_1_151.{ec_u_1} R h

@[reducible] noncomputable def ec33358_11306_1_200.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_11306_1_158.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11306_1_201.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h) → Finset.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_11306_1_168.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_11306_1_204 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11306_1_170 token token_1 token_2

@[reducible] noncomputable def ec33358_11306_1_207.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → (l : @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h)) → @Set.InjOn.{ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_178.{ec_u_2} σ m) (@Set.preimage.{ec_u_2, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_178.{ec_u_2} σ m) (@SetLike.coe.{ec_u_2, ec_u_2} (Finset.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)) (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (@Finset.instSetLike.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5)) (@Finsupp.support.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h) l))) → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (ec33358_11306_1_98.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_179.{ec_u_1, ec_u_2} R σ h m

@[reducible] noncomputable def ec33358_11306_1_210 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_11306_1_204 token token_1 token_2)

@[reducible] noncomputable def ec33358_11306_1_211.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Finsupp.{ec_u_2, ec_u_1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) R (@MulZeroClass.toZero.{ec_u_1} R (@instMulZeroClassOfSemiring.{ec_u_1} R (ec33358_11306_1_69.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (p : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ ec33358_11306_1_171.{ec_u_1, ec_u_2} R σ h p

@[reducible] noncomputable def ec33358_11306_1_221.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_197.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11306_1_222.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_221.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11306_1_224.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_11306_1_200.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11306_1_233.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11 :=
  fun (σ : Type ec_u_2) (x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_117.{ec_u_2} σ x

@[reducible] noncomputable def ec33358_11306_1_235 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11306_1_210 token token_1 token_2

@[reducible] noncomputable def ec33358_11306_1_236 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11306_1_204 token token_1 token_2

@[reducible] noncomputable def ec33358_11306_1_239.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_116.{ec_u_2} σ x m

@[reducible] noncomputable def ec33358_11306_1_240.{ec_u_2} :
    (σ : Type ec_u_2) → (m x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → Decidable (@LE.le.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) (@Finsupp.instLE.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) (@Preorder.toLE.{0} Nat (@PartialOrder.toPreorder.{0} Nat Nat.instPartialOrder))) m x) :=
  fun (σ : Type ec_u_2) (m x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_187.{ec_u_2} σ m x

@[reducible] noncomputable def ec33358_11306_1_241.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (m x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_77.{ec_u_2} σ (ec33358_11306_1_239.{ec_u_2} σ m x)

@[reducible] noncomputable def ec33358_11306_1_243.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (m x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_82.{ec_u_2} σ (@LE.le.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_78.{ec_u_2} σ) m x) (ec33358_11306_1_240.{ec_u_2} σ m x)

@[reducible] noncomputable def ec33358_11306_1_244.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (m x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_243.{ec_u_2} σ m x (ec33358_11306_1_241.{ec_u_2} σ m x)

@[reducible] noncomputable def ec33358_11306_1_247.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_11306_1_224.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_11306_1_250.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_11 :=
  fun (σ : Type ec_u_2) (x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_233.{ec_u_2} σ x

@[reducible] noncomputable def ec33358_11306_1_256.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_239.{ec_u_2} σ m x

@[reducible] noncomputable def ec33358_11306_1_257 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11306_1_236 token token_1 token_2

@[reducible] noncomputable def ec33358_11306_1_259 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 token_3 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_11306_1_235 token token_1 token_2 token_3

@[reducible] noncomputable def ec33358_11306_1_266.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_77.{ec_u_2} σ e'

@[reducible] noncomputable def ec33358_11306_1_267.{ec_u_2} :
    (σ : Type ec_u_2) → (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → (b : @Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) → Decidable (@LE.le.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) (@Finsupp.instLE.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) (@Preorder.toLE.{0} Nat (@PartialOrder.toPreorder.{0} Nat Nat.instPartialOrder))) m b) :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_187.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_11306_1_268.{ec_u_2} :
    (σ : Type ec_u_2) → (m e : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → Decidable (@LE.le.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) (@Finsupp.instLE.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) (@Preorder.toLE.{0} Nat (@PartialOrder.toPreorder.{0} Nat Nat.instPartialOrder))) m e) :=
  fun (σ : Type ec_u_2) (m e : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_267.{ec_u_2} σ m e

@[reducible] noncomputable def ec33358_11306_1_269.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m e : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_116.{ec_u_2} σ e m

@[reducible] noncomputable def ec33358_11306_1_270.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_120.{ec_u_2} σ e' m

@[reducible] noncomputable def ec33358_11306_1_271.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_196.{ec_u_2} σ m e'

@[reducible] noncomputable def ec33358_11306_1_272.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (m e : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_77.{ec_u_2} σ (ec33358_11306_1_269.{ec_u_2} σ m e)

@[reducible] noncomputable def ec33358_11306_1_273.{ec_u_2} :
    (σ : Type ec_u_2) → (m e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) → Decidable (@LE.le.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) (@Finsupp.instLE.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))) (@Preorder.toLE.{0} Nat (@PartialOrder.toPreorder.{0} Nat Nat.instPartialOrder))) m (ec33358_11306_1_271.{ec_u_2} σ m e')) :=
  fun (σ : Type ec_u_2) (m e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_267.{ec_u_2} σ m (ec33358_11306_1_271.{ec_u_2} σ m e')

@[reducible] noncomputable def ec33358_11306_1_274.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_116.{ec_u_2} σ (ec33358_11306_1_271.{ec_u_2} σ m e') m

@[reducible] noncomputable def ec33358_11306_1_275.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (m e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_77.{ec_u_2} σ (ec33358_11306_1_274.{ec_u_2} σ m e')

@[reducible] noncomputable def ec33358_11306_1_277.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (m e : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_82.{ec_u_2} σ (@LE.le.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_78.{ec_u_2} σ) m e) (ec33358_11306_1_268.{ec_u_2} σ m e) (ec33358_11306_1_272.{ec_u_2} σ m e) (ec33358_11306_1_79.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_11306_1_280.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (m e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_82.{ec_u_2} σ (@LE.le.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) (ec33358_11306_1_78.{ec_u_2} σ) m (ec33358_11306_1_271.{ec_u_2} σ m e')) (ec33358_11306_1_273.{ec_u_2} σ m e') (ec33358_11306_1_275.{ec_u_2} σ m e') (ec33358_11306_1_79.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_11306_1_283.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_266.{ec_u_2} σ e'

@[reducible] noncomputable def ec33358_11306_1_285.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_266.{ec_u_2} σ e'

@[reducible] noncomputable def ec33358_11306_1_286.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (m e : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_272.{ec_u_2} σ m e

@[reducible] noncomputable def ec33358_11306_1_287.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_270.{ec_u_2} σ m e'

@[reducible] noncomputable def ec33358_11306_1_288.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m e : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_269.{ec_u_2} σ m e

@[reducible] noncomputable def ec33358_11306_1_289.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_287.{ec_u_2} σ m e'

@[reducible] noncomputable def ec33358_11306_1_290.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_266.{ec_u_2} σ e'

@[reducible] noncomputable def ec33358_11306_1_291.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (m e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_280.{ec_u_2} σ m e'

@[reducible] noncomputable def ec33358_11306_1_292.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → Option.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) :=
  fun (σ : Type ec_u_2) (m e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_275.{ec_u_2} σ m e'

@[reducible] noncomputable def ec33358_11306_1_293.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 → @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5 :=
  fun (σ : Type ec_u_2) (m e' : @Finsupp.{ec_u_2, 0} σ Nat ec33358_11306_1_5) ↦ ec33358_11306_1_271.{ec_u_2} σ m e'

section
open AddMonoidAlgebra


@[reducible] noncomputable def ec33358_12426_1_0 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec33358_12426_1_1.{ec_u_2, ec_u_3} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 2} (Type ec_u_3) fun (β : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_2 + 1) (ec_u_3 + 1)} (α → β → Prod.{ec_u_2, ec_u_3} α β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, max ec_u_2 ec_u_3} α (fun (fst : α) ↦ β → Prod.{ec_u_2, ec_u_3} α β) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_3 + 1, max ec_u_2 ec_u_3} β (fun (snd : β) ↦ Prod.{ec_u_2, ec_u_3} α β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repProd.{ec_u_2, ec_u_3} α β inst inst_1) (@Prod.mk.{ec_u_2, ec_u_3} α β)

@[reducible] noncomputable def ec33358_12426_1_2.{ec_u_2, ec_u_3} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_12426_1_1.{ec_u_2, ec_u_3} OAI.NumberTheory.Transcendence.Effective.can_pair.{ec_u_2, ec_u_3}

@[reducible] noncomputable def ec33358_12426_1_3.{ec_u_2, ec_u_3} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec33358_12426_1_2.{ec_u_2, ec_u_3} (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec33358_12426_1_4.{ec_u_2, ec_u_3} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.app ec33358_12426_1_3.{ec_u_2, ec_u_3} OAI.NumberTheory.Transcendence.Effective.EProg.here

@[reducible] noncomputable def ec33358_12426_1_5.{ec_u_2, ec_u_3} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_12426_1_4.{ec_u_2, ec_u_3}

@[reducible] noncomputable def ec33358_12426_1_20.{ec_u_2, ec_u_3} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 2} (Type ec_u_3) fun (β : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_3 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{max (ec_u_2 + 1) (ec_u_3 + 1)} (Prod.{ec_u_2, ec_u_3} α β) (@OAI.NumberTheory.Transcendence.Effective.repProd.{ec_u_2, ec_u_3} α β inst inst_1) fun (p : Prod.{ec_u_2, ec_u_3} α β) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{1} OAI.NumberTheory.Transcendence.Effective.ETask fun (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (OAI.NumberTheory.Transcendence.Effective.eCase (@OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_2 + 1} α inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_3 + 1} β inst_1 fun (y : β) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (@Eq.{max (ec_u_2 + 1) (ec_u_3 + 1)} (Prod.{ec_u_2, ec_u_3} α β) p (@Prod.mk.{ec_u_2, ec_u_3} α β x y)) fun (x : @Eq.{max (ec_u_2 + 1) (ec_u_3 + 1)} (Prod.{ec_u_2, ec_u_3} α β) p (@Prod.mk.{ec_u_2, ec_u_3} α β x y)) ↦ A)) (@OAI.NumberTheory.Transcendence.Effective.splitOnE.{max (ec_u_2 + 1) (ec_u_3 + 1)} (Prod.{ec_u_2, ec_u_3} α β) p A)

@[reducible] noncomputable def ec33358_12426_1_56.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → (M → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_2 + 1} M h

@[reducible] noncomputable def ec33358_12426_1_57.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_12426_1_58.{ec_u_2} :
    (M : Type ec_u_2) → AddMonoid.{ec_u_2} M → AddZeroClass.{ec_u_2} M :=
  fun (M : Type ec_u_2) (h : AddMonoid.{ec_u_2} M) ↦ @AddMonoid.toAddZeroClass.{ec_u_2} M h

@[reducible] noncomputable def ec33358_12426_1_59.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → M → N → Prod.{ec_u_2, ec_u_3} M N :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) ↦ @Prod.mk.{ec_u_2, ec_u_3} M N

@[reducible] noncomputable def ec33358_12426_1_60.{ec_u_2} :
    (M : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → M → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} M h

@[reducible] noncomputable def ec33358_12426_1_61.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → (N → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_3 + 1} N h

@[reducible] noncomputable def ec33358_12426_1_62.{ec_u_3} :
    (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_3 + 1} N h

@[reducible] noncomputable def ec33358_12426_1_63.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_12426_1_64.{ec_u_3} :
    (N : Type ec_u_3) → AddMonoid.{ec_u_3} N → AddZeroClass.{ec_u_3} N :=
  fun (N : Type ec_u_3) (h : AddMonoid.{ec_u_3} N) ↦ @AddMonoid.toAddZeroClass.{ec_u_3} N h

@[reducible] noncomputable def ec33358_12426_1_65.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → N → R → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.single.{ec_u_1, ec_u_3} R N h

@[reducible] noncomputable def ec33358_12426_1_66.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) ↦ @OAI.NumberTheory.Transcendence.Effective.splitOnE.{max (ec_u_2 + 1) (ec_u_3 + 1)} (Prod.{ec_u_2, ec_u_3} M N)

@[reducible] noncomputable def ec33358_12426_1_67.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_3 + 1) (ec_u_2 + 1)} (Prod.{ec_u_2, ec_u_3} M N) :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ @OAI.NumberTheory.Transcendence.Effective.repProd.{ec_u_2, ec_u_3} M N h h_1

@[reducible] noncomputable def ec33358_12426_1_70.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_3} N → Semiring.{max ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) :=
  fun (R : Type ec_u_1) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, ec_u_3} R N h h_1

@[reducible] noncomputable def ec33358_12426_1_71.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_3} M N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.single.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h

@[reducible] noncomputable def ec33358_12426_1_72.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{max (max ec_u_2 ec_u_3) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instAddMonoid.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h

@[reducible] noncomputable def ec33358_12426_1_74.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Prod.{ec_u_2, ec_u_3} M N → R → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.single.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h

@[reducible] noncomputable def ec33358_12426_1_76.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → {β : @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → Type (max (max ec_u_3 ec_u_2) ec_u_1)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_3 ec_u_2) ec_u_1) + 1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → ((x : @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_3 ec_u_2) ec_u_1) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_3 ec_u_2) ec_u_1) + 1} ((x : @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → β x) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max (max ec_u_3 ec_u_2) ec_u_1) + 1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h)

@[reducible] noncomputable def ec33358_12426_1_77.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → AddZeroClass.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @AddMonoid.toAddZeroClass.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h)

@[reducible] noncomputable def ec33358_12426_1_78.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → @RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max ec_u_2 ec_u_3 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.instMul.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h (@Prod.instAdd.{ec_u_2, ec_u_3} M N (@AddZero.toAdd.{ec_u_2} M (@AddZeroClass.toAddZero.{ec_u_2} M (@AddMonoid.toAddZeroClass.{ec_u_2} M h_1))) (@AddZero.toAdd.{ec_u_3} N (@AddZeroClass.toAddZero.{ec_u_3} N (@AddMonoid.toAddZeroClass.{ec_u_3} N h_2))))) (@AddMonoidAlgebra.instMul.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_3} R N h h_2) (@AddZero.toAdd.{ec_u_2} M (@AddZeroClass.toAddZero.{ec_u_2} M (@AddMonoid.toAddZeroClass.{ec_u_2} M h_1)))) (@Distrib.toAdd.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@instDistribOfSemiring.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.semiring.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h (@Prod.instAddMonoid.{ec_u_2, ec_u_3} M N h_1 h_2)))) (@Distrib.toAdd.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_3} R N h h_2)) (@instDistribOfSemiring.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.semiring.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_3} R N h h_2) h_1))) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @AddMonoidAlgebra.curryRingEquiv.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2

@[reducible] noncomputable def ec33358_12426_1_79.{ec_u_2} :
    (M : Type ec_u_2) → AddMonoid.{ec_u_2} M → Add.{ec_u_2} M :=
  fun (M : Type ec_u_2) (h : AddMonoid.{ec_u_2} M) ↦ @AddZero.toAdd.{ec_u_2} M (@AddZeroClass.toAddZero.{ec_u_2} M (ec33358_12426_1_58.{ec_u_2} M h))

@[reducible] noncomputable def ec33358_12426_1_80.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → HAdd.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @instHAdd.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h)

@[reducible] noncomputable def ec33358_12426_1_81.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddZeroClass.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → AddZero.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @AddZeroClass.toAddZero.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h)

@[reducible] noncomputable def ec33358_12426_1_83.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Zero.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → OfNat.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (nat_lit 0) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @Zero.toOfNat0.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h)

@[reducible] noncomputable def ec33358_12426_1_84.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → {β : @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → Type (max (max ec_u_1 ec_u_2) ec_u_3)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → ((x : @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1} ((x : @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → β x) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h)

@[reducible] noncomputable def ec33358_12426_1_86.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → OfNat.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (nat_lit 0) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @OfNat.ofNat.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (nat_lit 0)

@[reducible] noncomputable def ec33358_12426_1_87.{ec_u_2, ec_u_3} :
    (M : Type ec_u_2) → (N : Type ec_u_3) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N → Prod.{ec_u_2, ec_u_3} M N → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (M : Type ec_u_2) (N : Type ec_u_3) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} M) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} N) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max ec_u_2 ec_u_3) + 1} (Prod.{ec_u_2, ec_u_3} M N) (ec33358_12426_1_67.{ec_u_2, ec_u_3} M N h h_1)

@[reducible] noncomputable def ec33358_12426_1_88.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ @AddMonoidAlgebra.single.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)

@[reducible] noncomputable def ec33358_12426_1_90.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → AddMonoid.{max ec_u_2 ec_u_1 ec_u_3} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ @AddMonoidAlgebra.instAddMonoid.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)

@[reducible] noncomputable def ec33358_12426_1_91.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → M → @AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ @AddMonoidAlgebra.single.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)

@[reducible] noncomputable def ec33358_12426_1_92.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Semiring.{max (max ec_u_2 ec_u_3) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h (@Prod.instAddMonoid.{ec_u_2, ec_u_3} M N h_1 h_2)

@[reducible] noncomputable def ec33358_12426_1_94.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → AddMonoid.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) → AddZeroClass.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ @AddMonoid.toAddZeroClass.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1))

@[reducible] noncomputable def ec33358_12426_1_95.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → {β : @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) → Type (max (max ec_u_1 ec_u_2) ec_u_3)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) → ((x : @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1} ((x : @AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) → β x) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1))

@[reducible] noncomputable def ec33358_12426_1_96.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → AddZeroClass.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) → AddZero.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ @AddZeroClass.toAddZero.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1))

@[reducible] noncomputable def ec33358_12426_1_98.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → NonAssocSemiring.{max ec_u_2 ec_u_1 ec_u_3} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @AddMonoidAlgebra.nonAssocSemiring.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) (ec33358_12426_1_58.{ec_u_2} M h_1)

@[reducible] noncomputable def ec33358_12426_1_99.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → NonAssocSemiring.{max (max ec_u_2 ec_u_3) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @AddMonoidAlgebra.nonAssocSemiring.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h (@Prod.instAddZeroClass.{ec_u_2, ec_u_3} M N (ec33358_12426_1_58.{ec_u_2} M h_1) (ec33358_12426_1_64.{ec_u_3} N h_2))

@[reducible] noncomputable def ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Mul.{max ec_u_2 ec_u_1 ec_u_3} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @AddMonoidAlgebra.instMul.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) (ec33358_12426_1_79.{ec_u_2} M h_1)

@[reducible] noncomputable def ec33358_12426_1_106.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → HAdd.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @HAdd.hAdd.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h)

@[reducible] noncomputable def ec33358_12426_1_108.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Add.{max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @AddSemigroup.toAdd.{max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoid.toAddSemigroup.{max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_72.{ec_u_1, ec_u_2, ec_u_3} R M N h))

@[reducible] noncomputable def ec33358_12426_1_109.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @AddSemigroup.toAdd.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoid.toAddSemigroup.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_72.{ec_u_1, ec_u_2, ec_u_3} R M N h))

@[reducible] noncomputable def ec33358_12426_1_110.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → MulZeroOneClass.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @NonAssocSemiring.toMulZeroOneClass.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_99.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)

@[reducible] noncomputable def ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Mul.{max (max ec_u_2 ec_u_3) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @AddMonoidAlgebra.instMul.{ec_u_1, max ec_u_2 ec_u_3} R (Prod.{ec_u_2, ec_u_3} M N) h (@Prod.instAdd.{ec_u_2, ec_u_3} M N (ec33358_12426_1_79.{ec_u_2} M h_1) (@AddZero.toAdd.{ec_u_3} N (@AddZeroClass.toAddZero.{ec_u_3} N (ec33358_12426_1_64.{ec_u_3} N h_2))))

@[reducible] noncomputable def ec33358_12426_1_112.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Zero.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @MulZeroClass.toZero.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@instMulZeroClassOfSemiring.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_92.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2))

@[reducible] noncomputable def ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @Distrib.toAdd.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@instDistribOfSemiring.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_92.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2))

@[reducible] noncomputable def ec33358_12426_1_114.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → MulZeroOneClass.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @NonAssocSemiring.toMulZeroOneClass.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (ec33358_12426_1_98.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)

@[reducible] noncomputable def ec33358_12426_1_115.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Zero.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @AddZero.toZero.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_81.{ec_u_1, ec_u_2, ec_u_3} R M N h (ec33358_12426_1_77.{ec_u_1, ec_u_2, ec_u_3} R M N h (ec33358_12426_1_72.{ec_u_1, ec_u_2, ec_u_3} R M N h)))

@[reducible] noncomputable def ec33358_12426_1_116.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → Zero.{max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @AddZero.toZero.{max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddZeroClass.toAddZero.{max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoid.toAddZeroClass.{max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_72.{ec_u_1, ec_u_2, ec_u_3} R M N h)))

@[reducible] noncomputable def ec33358_12426_1_118.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ @AddSemigroup.toAdd.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) (@AddMonoid.toAddSemigroup.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) (ec33358_12426_1_90.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1))

@[reducible] noncomputable def ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @Distrib.toAdd.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@instDistribOfSemiring.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.semiring.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2) h_1))

@[reducible] noncomputable def ec33358_12426_1_120.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_86.{ec_u_1, ec_u_2, ec_u_3} R M N h (ec33358_12426_1_83.{ec_u_1, ec_u_2, ec_u_3} R M N h (ec33358_12426_1_112.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2))

@[reducible] noncomputable def ec33358_12426_1_121.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @OfNat.ofNat.{max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (nat_lit 0) (@Zero.toOfNat0.{max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_116.{ec_u_1, ec_u_2, ec_u_3} R M N h))

@[reducible] noncomputable def ec33358_12426_1_122.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h → @AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) ↦ @HAdd.hAdd.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@instHAdd.{max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_108.{ec_u_1, ec_u_2, ec_u_3} R M N h))

@[reducible] noncomputable def ec33358_12426_1_123.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → Add.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ @AddCommMagma.toAdd.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) (@AddCommSemigroup.toAddCommMagma.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) (@AddCommMonoid.toAddCommSemigroup.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) (@AddMonoidAlgebra.instAddCommMonoid.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1))))

@[reducible] noncomputable def ec33358_12426_1_124.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → Zero.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ @AddZero.toZero.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) (@AddZeroClass.toAddZero.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) (@AddMonoid.toAddZeroClass.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) (ec33358_12426_1_90.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1)))

@[reducible] noncomputable def ec33358_12426_1_125.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → Zero.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ @AddZero.toZero.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) (ec33358_12426_1_96.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 (ec33358_12426_1_94.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 (ec33358_12426_1_90.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1)))

@[reducible] noncomputable def ec33358_12426_1_126.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → AddMonoid.{ec_u_3} N → AddZero.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_81.{ec_u_1, ec_u_2, ec_u_3} R M N h (ec33358_12426_1_77.{ec_u_1, ec_u_2, ec_u_3} R M N h (@AddMonoidWithOne.toAddMonoid.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddCommMonoidWithOne.toAddMonoidWithOne.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@NonAssocSemiring.toAddCommMonoidWithOne.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_99.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)))))

@[reducible] noncomputable def ec33358_12426_1_129.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_3} N) → @AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_3} N) ↦ @OfNat.ofNat.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) (nat_lit 0) (@Zero.toOfNat0.{max (max ec_u_1 ec_u_3) ec_u_2} (@AddMonoidAlgebra.{max ec_u_1 ec_u_3, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_1)) (ec33358_12426_1_124.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1))

@[reducible] noncomputable def ec33358_12426_1_130.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → AddMonoid.{ec_u_2} M → (h_2 : AddMonoid.{ec_u_3} N) → AddZero.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ ec33358_12426_1_96.{ec_u_1, ec_u_2, ec_u_3} R M N h h_2 (ec33358_12426_1_94.{ec_u_1, ec_u_2, ec_u_3} R M N h h_2 (@AddMonoidWithOne.toAddMonoid.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddCommMonoidWithOne.toAddMonoidWithOne.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@NonAssocSemiring.toAddCommMonoidWithOne.{max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (ec33358_12426_1_98.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)))))

@[reducible] noncomputable def ec33358_12426_1_133.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → EquivLike.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @RingEquiv.instEquivLike.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)

@[reducible] noncomputable def ec33358_12426_1_134.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → EquivLike.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @RingEquiv.instEquivLike.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)

@[reducible] noncomputable def ec33358_12426_1_135.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → @RingEquiv.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @RingEquiv.symm.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_78.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)

@[reducible] noncomputable def ec33358_12426_1_136.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → @RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @RingEquiv.symm.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_78.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)

@[reducible] noncomputable def ec33358_12426_1_137.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → FunLike.{max (max (ec_u_1 + 1) (ec_u_2 + 1)) (ec_u_3 + 1), (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @EquivLike.toFunLike.{max (max (ec_u_1 + 1) (ec_u_2 + 1)) (ec_u_3 + 1), (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_3 ec_u_2) ec_u_1, max (max ec_u_3 ec_u_2) ec_u_1} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_134.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)

@[reducible] noncomputable def ec33358_12426_1_138.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → FunLike.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @EquivLike.toFunLike.{(max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_134.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)

@[reducible] noncomputable def ec33358_12426_1_139.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → FunLike.{max (max (ec_u_1 + 1) (ec_u_2 + 1)) (ec_u_3 + 1), (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @EquivLike.toFunLike.{max (max (ec_u_1 + 1) (ec_u_2 + 1)) (ec_u_3 + 1), (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (ec33358_12426_1_134.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)

@[reducible] noncomputable def ec33358_12426_1_140.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (M : Type ec_u_2) → (N : Type ec_u_3) → (h : Semiring.{ec_u_1} R) → (h_1 : AddMonoid.{ec_u_2} M) → (h_2 : AddMonoid.{ec_u_3} N) → FunLike.{max (max (ec_u_1 + 1) (ec_u_2 + 1)) (ec_u_3 + 1), (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) :=
  fun (R : Type ec_u_1) (M : Type ec_u_2) (N : Type ec_u_3) (h : Semiring.{ec_u_1} R) (h_1 : AddMonoid.{ec_u_2} M) (h_2 : AddMonoid.{ec_u_3} N) ↦ @EquivLike.toFunLike.{max (max (ec_u_1 + 1) (ec_u_2 + 1)) (ec_u_3 + 1), (max (max ec_u_1 ec_u_2) ec_u_3) + 1, (max (max ec_u_1 ec_u_2) ec_u_3) + 1} (@RingEquiv.{max (max ec_u_1 ec_u_2) ec_u_3, max (max ec_u_1 ec_u_2) ec_u_3} (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (ec33358_12426_1_111.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_101.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_113.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2) (ec33358_12426_1_119.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)) (@AddMonoidAlgebra.{ec_u_1, max ec_u_3 ec_u_2} R (Prod.{ec_u_2, ec_u_3} M N) h) (@AddMonoidAlgebra.{max ec_u_3 ec_u_1, ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_3} R N h) M (ec33358_12426_1_70.{ec_u_1, ec_u_3} R N h h_2)) (ec33358_12426_1_133.{ec_u_1, ec_u_2, ec_u_3} R M N h h_1 h_2)

end

end OAI.NumberTheory.Transcendence.Effective.Mv
end
end
end


