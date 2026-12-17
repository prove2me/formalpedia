-- Prove2me | Definitions.hex_7c.hex_36.Def_OAIQ844VE423
-- name    : OAIQ844VE423
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T23:13:21.27939+00:00
-- url     : https://prove2.me/theorems/7c3697bb-36ca-5ab1-833e-b7c9dd3f89b9
-- title:
--   Definitions bundle OAIQ844VE423 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 437 declarations of OpenAI's Lean: 436 definitions and 1 theorem. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_2805_1_226`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec85815_3236_1_131`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_100`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_101`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_102`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_103`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_104`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_106`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_108`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_116`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_117`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_120`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_121`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_125`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_127`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_128`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_129`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_134`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_135`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_142`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_143`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_146`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_149`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_150`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_156`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_158`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_161`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_162`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_163`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_164`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_165`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_166`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_168`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_172`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_176`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_177`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_180`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_181`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_182`, `OAI.NumberTheory.Transcendence.Effective.Mv.ec33358_14490_1_183` and 396 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Obstruction_HermiteCost`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/HermiteCost.lean), [`Transcendence_Eff_MvPolynomial`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/MvPolynomial.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE414`, `OAIQ844VE415`, `OAIQ844VE416` and `OAIQ844VE417` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE428` and `OAIQ844VE431`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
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
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Ring.Basic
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_94.hex_fe.Def_OAIQ844VE414
import Definitions.hex_cb.hex_25.Def_OAIQ844VE415
import Definitions.hex_ad.hex_22.Def_OAIQ844VE416
import Definitions.hex_eb.hex_0b.Def_OAIQ844VE417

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
theorem ec27162_8072_1_5989 :
    ∀ (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec27162_8072_1_4304 A D κ H c B K S T) (Nat.add k l) (Bool.or s t) :=
  fun (A D κ H c B K : Real) (S : OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData A D κ H c) (T : Real) ↦ ec27162_8072_1_5894 A D κ H c B K S T

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_HermiteCost
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on Hermite transport after congruence correction

At interpolation parameter `f` the jet length is about `f^5 * q`.
The resulting normalized leakage, including the correction, is at
most `f^4`. The target shifts have absolute value at most `exp (f^100 * H)`.
The helpers use smaller shifts, of log size at most `span P 360`.
The row sums of each corrected matrix have log size at most `f^4`
times the rate at its label.

The uncorrected estimate is `ABC.Transport.Hermite.Fits.good`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

section

end

open Hermite Filter

variable {P : ProbeParameters} {C : Setup P} {f : ℝ} {m ν : ℕ}

@[reducible] noncomputable def ec85815_2805_1_226 :
    Nat :=
  Nat.mul (nat_lit 10) ec85815_2805_1_218

variable (hf : InterpolationScale P f) (hc : Count C f m ν)
include hf hc

omit hf hc in
@[reducible] noncomputable def ec85815_3236_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22915844) ec85815_3236_1_115

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_MvPolynomial
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instModuleR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraQR _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece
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

@[reducible] noncomputable def ec33358_14490_1_73.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (S : Type ec_u_3) → (h_1 : CommSemiring.{ec_u_3} S) → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) → @RingEquiv.{ec_u_3, ec_u_1} S R (ec33358_14490_1_48.{ec_u_3} S h_1) (ec33358_14490_1_51.{ec_u_1} R h) (ec33358_14490_1_52.{ec_u_3} S h_1) (ec33358_14490_1_50.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (S : Type ec_u_3) (h_1 : CommSemiring.{ec_u_3} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1)))) ↦ ec33358_14490_1_34.{ec_u_1, ec_u_3} R S (ec33358_14490_1_51.{ec_u_1} R h) (ec33358_14490_1_48.{ec_u_3} S h_1) (ec33358_14490_1_50.{ec_u_1} R h) (ec33358_14490_1_52.{ec_u_3} S h_1) f

@[reducible] noncomputable def ec33358_14490_1_74.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_70.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 (@RingEquiv.toRingHom.{ec_u_1, ec_u_3} R S (ec33358_14490_1_44.{ec_u_1} R h) (ec33358_14490_1_43.{ec_u_3} S h_2) f)

@[reducible] noncomputable def ec33358_14490_1_75.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (S : Type ec_u_3) → (h_1 : CommSemiring.{ec_u_3} S) → EquivLike.{max (ec_u_3 + 1) (ec_u_1 + 1), ec_u_1 + 1, ec_u_3 + 1} (@RingEquiv.{ec_u_1, ec_u_3} R S (ec33358_14490_1_57.{ec_u_1} R h) (ec33358_14490_1_55.{ec_u_3} S h_1) (ec33358_14490_1_56.{ec_u_1} R h) (ec33358_14490_1_58.{ec_u_3} S h_1)) R S :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (S : Type ec_u_3) (h_1 : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_38.{ec_u_1, ec_u_3} R S (ec33358_14490_1_57.{ec_u_1} R h) (ec33358_14490_1_55.{ec_u_3} S h_1) (ec33358_14490_1_56.{ec_u_1} R h) (ec33358_14490_1_58.{ec_u_3} S h_1)

@[reducible] noncomputable def ec33358_14490_1_76.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (S : Type ec_u_3) → (h_1 : CommSemiring.{ec_u_3} S) → EquivLike.{max (ec_u_1 + 1) (ec_u_3 + 1), ec_u_3 + 1, ec_u_1 + 1} (@RingEquiv.{ec_u_3, ec_u_1} S R (ec33358_14490_1_55.{ec_u_3} S h_1) (ec33358_14490_1_57.{ec_u_1} R h) (ec33358_14490_1_58.{ec_u_3} S h_1) (ec33358_14490_1_56.{ec_u_1} R h)) S R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (S : Type ec_u_3) (h_1 : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_37.{ec_u_1, ec_u_3} R S (ec33358_14490_1_55.{ec_u_3} S h_1) (ec33358_14490_1_57.{ec_u_1} R h) (ec33358_14490_1_58.{ec_u_3} S h_1) (ec33358_14490_1_56.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_14490_1_77.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_1 + 1) (ec_u_3 + 1)} (@RingEquiv.{ec_u_3, ec_u_1} S R (ec33358_14490_1_55.{ec_u_3} S h_2) (ec33358_14490_1_57.{ec_u_1} R h) (ec33358_14490_1_58.{ec_u_3} S h_2) (ec33358_14490_1_56.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) ↦ @OAI.NumberTheory.Transcendence.Effective.repRingEquiv.{ec_u_3, ec_u_1} S R (ec33358_14490_1_55.{ec_u_3} S h_2) (ec33358_14490_1_58.{ec_u_3} S h_2) (ec33358_14490_1_57.{ec_u_1} R h) (ec33358_14490_1_56.{ec_u_1} R h) h_3 h_1

@[reducible] noncomputable def ec33358_14490_1_80.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_1 + 1) (ec_u_3 + 1)} (@RingEquiv.{ec_u_1, ec_u_3} R S (ec33358_14490_1_51.{ec_u_1} R h) (ec33358_14490_1_48.{ec_u_3} S h_2) (ec33358_14490_1_50.{ec_u_1} R h) (ec33358_14490_1_52.{ec_u_3} S h_2)) (ec33358_14490_1_35.{ec_u_1, ec_u_3} R S (ec33358_14490_1_51.{ec_u_1} R h) (ec33358_14490_1_50.{ec_u_1} R h) (ec33358_14490_1_48.{ec_u_3} S h_2) (ec33358_14490_1_52.{ec_u_3} S h_2) h_1 h_3) f

@[reducible] noncomputable def ec33358_14490_1_82.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_69.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 (@RingEquiv.toRingHom.{ec_u_3, ec_u_1} S R (ec33358_14490_1_43.{ec_u_3} S h_2) (ec33358_14490_1_44.{ec_u_1} R h) (ec33358_14490_1_73.{ec_u_1, ec_u_3} R h S h_2 f))

@[reducible] noncomputable def ec33358_14490_1_83.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_1 + 1) (ec_u_3 + 1)} (@RingEquiv.{ec_u_1, ec_u_3} R S (ec33358_14490_1_57.{ec_u_1} R h) (ec33358_14490_1_55.{ec_u_3} S h_2) (ec33358_14490_1_56.{ec_u_1} R h) (ec33358_14490_1_58.{ec_u_3} S h_2)) (ec33358_14490_1_35.{ec_u_1, ec_u_3} R S (ec33358_14490_1_57.{ec_u_1} R h) (ec33358_14490_1_56.{ec_u_1} R h) (ec33358_14490_1_55.{ec_u_3} S h_2) (ec33358_14490_1_58.{ec_u_3} S h_2) h_1 h_3) f

@[reducible] noncomputable def ec33358_14490_1_89.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (S : Type ec_u_3) → (h_1 : CommSemiring.{ec_u_3} S) → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_3} σ S h_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (S : Type ec_u_3) (h_1 : CommSemiring.{ec_u_3} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1)))) ↦ @DFunLike.coe.{max ((max ec_u_1 ec_u_2) + 1) ((max ec_u_2 ec_u_3) + 1), (max ec_u_1 ec_u_2) + 1, (max ec_u_2 ec_u_3) + 1} (@RingEquiv.{max ec_u_1 ec_u_2, max ec_u_2 ec_u_3} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_59.{ec_u_1, ec_u_2} R σ h) (ec33358_14490_1_62.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_67.{ec_u_1, ec_u_2} R σ h) (ec33358_14490_1_68.{ec_u_2, ec_u_3} σ S h_1)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (fun (x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ @MvPolynomial.{ec_u_2, ec_u_3} σ S h_1) (@EquivLike.toFunLike.{max ((max ec_u_1 ec_u_2) + 1) ((max ec_u_2 ec_u_3) + 1), (max ec_u_1 ec_u_2) + 1, (max ec_u_2 ec_u_3) + 1} (@RingEquiv.{max ec_u_1 ec_u_2, max ec_u_2 ec_u_3} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_59.{ec_u_1, ec_u_2} R σ h) (ec33358_14490_1_62.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_67.{ec_u_1, ec_u_2} R σ h) (ec33358_14490_1_68.{ec_u_2, ec_u_3} σ S h_1)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_3} σ S h_1) (@RingEquiv.instEquivLike.{max ec_u_1 ec_u_2, max ec_u_2 ec_u_3} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_59.{ec_u_1, ec_u_2} R σ h) (ec33358_14490_1_62.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_67.{ec_u_1, ec_u_2} R σ h) (ec33358_14490_1_68.{ec_u_2, ec_u_3} σ S h_1))) (ec33358_14490_1_49.{ec_u_1, ec_u_2, ec_u_3} R σ h S h_1 f)

@[reducible] noncomputable def ec33358_14490_1_94.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (S : Type ec_u_3) → (h_1 : CommSemiring.{ec_u_3} S) → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) → @MvPolynomial.{ec_u_2, ec_u_3} σ S h_1 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (S : Type ec_u_3) (h_1 : CommSemiring.{ec_u_3} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1)))) ↦ @DFunLike.coe.{max ((max ec_u_1 ec_u_2) + 1) ((max ec_u_2 ec_u_3) + 1), (max ec_u_2 ec_u_3) + 1, (max ec_u_1 ec_u_2) + 1} (@RingEquiv.{max ec_u_2 ec_u_3, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_3} σ S h_1) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_14490_1_62.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_59.{ec_u_1, ec_u_2} R σ h) (ec33358_14490_1_68.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_67.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_3} σ S h_1) (fun (x : @MvPolynomial.{ec_u_2, ec_u_3} σ S h_1) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@EquivLike.toFunLike.{max ((max ec_u_1 ec_u_2) + 1) ((max ec_u_2 ec_u_3) + 1), (max ec_u_2 ec_u_3) + 1, (max ec_u_1 ec_u_2) + 1} (@RingEquiv.{max ec_u_2 ec_u_3, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_3} σ S h_1) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_14490_1_62.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_59.{ec_u_1, ec_u_2} R σ h) (ec33358_14490_1_68.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_67.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_3} σ S h_1) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@RingEquiv.instEquivLike.{max ec_u_2 ec_u_3, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_3} σ S h_1) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_14490_1_62.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_59.{ec_u_1, ec_u_2} R σ h) (ec33358_14490_1_68.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_67.{ec_u_1, ec_u_2} R σ h))) (@RingEquiv.symm.{max ec_u_1 ec_u_2, max ec_u_2 ec_u_3} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_59.{ec_u_1, ec_u_2} R σ h) (ec33358_14490_1_62.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_67.{ec_u_1, ec_u_2} R σ h) (ec33358_14490_1_68.{ec_u_2, ec_u_3} σ S h_1) (ec33358_14490_1_49.{ec_u_1, ec_u_2, ec_u_3} R σ h S h_1 f))

@[reducible] noncomputable def ec33358_14490_1_97 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_14490_1_98.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Mul.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_14490_1_57.{ec_u_1} R h

@[reducible] noncomputable def ec33358_14490_1_99.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Add.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_14490_1_56.{ec_u_1} R h

@[reducible] noncomputable def ec33358_14490_1_100.{ec_u_3} :
    (S : Type ec_u_3) → CommSemiring.{ec_u_3} S → NonAssocSemiring.{ec_u_3} S :=
  fun (S : Type ec_u_3) (h : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_43.{ec_u_3} S h

@[reducible] noncomputable def ec33358_14490_1_101.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → NonAssocSemiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_14490_1_44.{ec_u_1} R h

@[reducible] noncomputable def ec33358_14490_1_102.{ec_u_3} :
    (S : Type ec_u_3) → CommSemiring.{ec_u_3} S → Add.{ec_u_3} S :=
  fun (S : Type ec_u_3) (h : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_58.{ec_u_3} S h

@[reducible] noncomputable def ec33358_14490_1_103.{ec_u_3} :
    (S : Type ec_u_3) → CommSemiring.{ec_u_3} S → Mul.{ec_u_3} S :=
  fun (S : Type ec_u_3) (h : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_55.{ec_u_3} S h

@[reducible] noncomputable def ec33358_14490_1_104.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → (S : Type ec_u_3) → (h : CommSemiring.{ec_u_3} S) → NonAssocSemiring.{max ec_u_2 ec_u_3} (@AddMonoidAlgebra.{ec_u_3, ec_u_2} S (@Finsupp.{ec_u_2, 0} σ Nat ec33358_14490_1_0) (ec33358_14490_1_32.{ec_u_3} S h)) :=
  fun (σ : Type ec_u_2) (S : Type ec_u_3) (h : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_60.{ec_u_2, ec_u_3} σ S h

@[reducible] noncomputable def ec33358_14490_1_106.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_14490_1_0) (ec33358_14490_1_39.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_14490_1_61.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_14490_1_108 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_14490_1_97 token)

@[reducible] noncomputable def ec33358_14490_1_116.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (S : Type ec_u_3) → (h_1 : CommSemiring.{ec_u_3} S) → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) → @RingEquiv.{ec_u_3, ec_u_1} S R (ec33358_14490_1_48.{ec_u_3} S h_1) (ec33358_14490_1_51.{ec_u_1} R h) (ec33358_14490_1_52.{ec_u_3} S h_1) (ec33358_14490_1_50.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (S : Type ec_u_3) (h_1 : CommSemiring.{ec_u_3} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1)))) ↦ ec33358_14490_1_73.{ec_u_1, ec_u_3} R h S h_1 f

@[reducible] noncomputable def ec33358_14490_1_117.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_1 + 1) (ec_u_3 + 1)} (@RingEquiv.{ec_u_3, ec_u_1} S R (ec33358_14490_1_55.{ec_u_3} S h_2) (ec33358_14490_1_57.{ec_u_1} R h) (ec33358_14490_1_58.{ec_u_3} S h_2) (ec33358_14490_1_56.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) ↦ ec33358_14490_1_77.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3

@[reducible] noncomputable def ec33358_14490_1_120.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (S : Type ec_u_3) → (h_1 : CommSemiring.{ec_u_3} S) → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @MvPolynomial.{ec_u_2, ec_u_3} σ S h_1 :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (S : Type ec_u_3) (h_1 : CommSemiring.{ec_u_3} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1)))) ↦ ec33358_14490_1_89.{ec_u_1, ec_u_2, ec_u_3} R σ h S h_1 f

@[reducible] noncomputable def ec33358_14490_1_121.{ec_u_1, ec_u_2, ec_u_3} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (S : Type ec_u_3) → (h_1 : CommSemiring.{ec_u_3} S) → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) → @MvPolynomial.{ec_u_2, ec_u_3} σ S h_1 → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (S : Type ec_u_3) (h_1 : CommSemiring.{ec_u_3} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1)))) ↦ ec33358_14490_1_94.{ec_u_1, ec_u_2, ec_u_3} R σ h S h_1 f

@[reducible] noncomputable def ec33358_14490_1_125.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_83.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 f

@[reducible] noncomputable def ec33358_14490_1_127.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_74.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 f

@[reducible] noncomputable def ec33358_14490_1_128.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_80.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 f

@[reducible] noncomputable def ec33358_14490_1_129.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_82.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 f

@[reducible] noncomputable def ec33358_14490_1_134.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → (S : Type ec_u_3) → (h : CommSemiring.{ec_u_3} S) → NonAssocSemiring.{max ec_u_2 ec_u_3} (@AddMonoidAlgebra.{ec_u_3, ec_u_2} S (@Finsupp.{ec_u_2, 0} σ Nat ec33358_14490_1_0) (ec33358_14490_1_32.{ec_u_3} S h)) :=
  fun (σ : Type ec_u_2) (S : Type ec_u_3) (h : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_104.{ec_u_2, ec_u_3} σ S h

@[reducible] noncomputable def ec33358_14490_1_135.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_14490_1_0) (ec33358_14490_1_39.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_14490_1_106.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_14490_1_142.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_128.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 f

@[reducible] noncomputable def ec33358_14490_1_143.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_127.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 f

@[reducible] noncomputable def ec33358_14490_1_146 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_14490_1_108 token token_1

@[reducible] noncomputable def ec33358_14490_1_149.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → (S : Type ec_u_3) → (h : CommSemiring.{ec_u_3} S) → NonAssocSemiring.{max ec_u_2 ec_u_3} (@AddMonoidAlgebra.{ec_u_3, ec_u_2} S (@Finsupp.{ec_u_2, 0} σ Nat ec33358_14490_1_0) (ec33358_14490_1_32.{ec_u_3} S h)) :=
  fun (σ : Type ec_u_2) (S : Type ec_u_3) (h : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_134.{ec_u_2, ec_u_3} σ S h

@[reducible] noncomputable def ec33358_14490_1_150.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_14490_1_0) (ec33358_14490_1_39.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_14490_1_135.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_14490_1_156.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_143.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 f

@[reducible] noncomputable def ec33358_14490_1_158.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_142.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 f

@[reducible] noncomputable def ec33358_14490_1_161.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Add.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_14490_1_99.{ec_u_1} R h

@[reducible] noncomputable def ec33358_14490_1_162.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Mul.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_14490_1_98.{ec_u_1} R h

@[reducible] noncomputable def ec33358_14490_1_163.{ec_u_3} :
    (S : Type ec_u_3) → CommSemiring.{ec_u_3} S → Add.{ec_u_3} S :=
  fun (S : Type ec_u_3) (h : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_102.{ec_u_3} S h

@[reducible] noncomputable def ec33358_14490_1_164.{ec_u_3} :
    (S : Type ec_u_3) → CommSemiring.{ec_u_3} S → Mul.{ec_u_3} S :=
  fun (S : Type ec_u_3) (h : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_103.{ec_u_3} S h

@[reducible] noncomputable def ec33358_14490_1_165.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → (S : Type ec_u_3) → (h : CommSemiring.{ec_u_3} S) → NonAssocSemiring.{max ec_u_2 ec_u_3} (@AddMonoidAlgebra.{ec_u_3, ec_u_2} S (@Finsupp.{ec_u_2, 0} σ Nat ec33358_14490_1_0) (ec33358_14490_1_32.{ec_u_3} S h)) :=
  fun (σ : Type ec_u_2) (S : Type ec_u_3) (h : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_104.{ec_u_2, ec_u_3} σ S h

@[reducible] noncomputable def ec33358_14490_1_166.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_14490_1_0) (ec33358_14490_1_39.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_14490_1_106.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_14490_1_168.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (S : Type ec_u_3) → (h_1 : CommSemiring.{ec_u_3} S) → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) → @RingEquiv.{ec_u_3, ec_u_1} S R (ec33358_14490_1_48.{ec_u_3} S h_1) (ec33358_14490_1_51.{ec_u_1} R h) (ec33358_14490_1_52.{ec_u_3} S h_1) (ec33358_14490_1_50.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (S : Type ec_u_3) (h_1 : CommSemiring.{ec_u_3} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1)))) ↦ ec33358_14490_1_116.{ec_u_1, ec_u_3} R h S h_1 f

@[reducible] noncomputable def ec33358_14490_1_172.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_1 + 1) (ec_u_3 + 1)} (@RingEquiv.{ec_u_3, ec_u_1} S R (ec33358_14490_1_55.{ec_u_3} S h_2) (ec33358_14490_1_57.{ec_u_1} R h) (ec33358_14490_1_58.{ec_u_3} S h_2) (ec33358_14490_1_56.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) ↦ ec33358_14490_1_117.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3

@[reducible] noncomputable def ec33358_14490_1_176.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_128.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 f

@[reducible] noncomputable def ec33358_14490_1_177.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_129.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 f

@[reducible] noncomputable def ec33358_14490_1_180.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Add.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_14490_1_161.{ec_u_1} R h

@[reducible] noncomputable def ec33358_14490_1_181 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_14490_1_108 token token_1

@[reducible] noncomputable def ec33358_14490_1_182.{ec_u_3} :
    (S : Type ec_u_3) → CommSemiring.{ec_u_3} S → Mul.{ec_u_3} S :=
  fun (S : Type ec_u_3) (h : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_164.{ec_u_3} S h

@[reducible] noncomputable def ec33358_14490_1_183.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Mul.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_14490_1_162.{ec_u_1} R h

@[reducible] noncomputable def ec33358_14490_1_184.{ec_u_3} :
    (S : Type ec_u_3) → CommSemiring.{ec_u_3} S → Add.{ec_u_3} S :=
  fun (S : Type ec_u_3) (h : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_163.{ec_u_3} S h

@[reducible] noncomputable def ec33358_14490_1_187.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_14490_1_0) (ec33358_14490_1_39.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_14490_1_166.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_14490_1_188.{ec_u_2, ec_u_3} :
    (σ : Type ec_u_2) → (S : Type ec_u_3) → (h : CommSemiring.{ec_u_3} S) → NonAssocSemiring.{max ec_u_2 ec_u_3} (@AddMonoidAlgebra.{ec_u_3, ec_u_2} S (@Finsupp.{ec_u_2, 0} σ Nat ec33358_14490_1_0) (ec33358_14490_1_32.{ec_u_3} S h)) :=
  fun (σ : Type ec_u_2) (S : Type ec_u_3) (h : CommSemiring.{ec_u_3} S) ↦ ec33358_14490_1_165.{ec_u_2, ec_u_3} σ S h

@[reducible] noncomputable def ec33358_14490_1_192.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → (S : Type ec_u_3) → (h_1 : CommSemiring.{ec_u_3} S) → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) → @RingEquiv.{ec_u_3, ec_u_1} S R (ec33358_14490_1_48.{ec_u_3} S h_1) (ec33358_14490_1_51.{ec_u_1} R h) (ec33358_14490_1_52.{ec_u_3} S h_1) (ec33358_14490_1_50.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (S : Type ec_u_3) (h_1 : CommSemiring.{ec_u_3} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_1)))) ↦ ec33358_14490_1_168.{ec_u_1, ec_u_3} R h S h_1 f

@[reducible] noncomputable def ec33358_14490_1_195.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_1 + 1) (ec_u_3 + 1)} (@RingEquiv.{ec_u_3, ec_u_1} S R (ec33358_14490_1_55.{ec_u_3} S h_2) (ec33358_14490_1_57.{ec_u_1} R h) (ec33358_14490_1_58.{ec_u_3} S h_2) (ec33358_14490_1_56.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) ↦ ec33358_14490_1_172.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3

@[reducible] noncomputable def ec33358_14490_1_198.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_177.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 f

@[reducible] noncomputable def ec33358_14490_1_199.{ec_u_1, ec_u_3} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (S : Type ec_u_3) → (h_2 : CommSemiring.{ec_u_3} S) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S → @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (S : Type ec_u_3) (h_2 : CommSemiring.{ec_u_3} S) (h_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_3 + 1} S) (f : @RingEquiv.{ec_u_1, ec_u_3} R S (@Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toMul.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2))) (@Distrib.toAdd.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) (@Distrib.toAdd.{ec_u_3} S (@instDistribOfSemiring.{ec_u_3} S (@CommSemiring.toSemiring.{ec_u_3} S h_2)))) ↦ ec33358_14490_1_176.{ec_u_1, ec_u_3} R h h_1 S h_2 h_3 f

@[reducible] noncomputable def ec33358_15031_1_0 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec33358_15031_1_1 :
    (Nat → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eInput.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec33358_15031_1_2 :
    Prop → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Prop OAI.NumberTheory.Transcendence.Effective.repProp

@[reducible] noncomputable def ec33358_15031_1_3 :
    Nat → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} Nat OAI.NumberTheory.Transcendence.Effective.repNat

@[reducible] noncomputable def ec33358_15031_1_4 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_15031_1_5 :
    HAdd.{0, 0, 0} Nat Nat Nat → Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat

@[reducible] noncomputable def ec33358_15031_1_6 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.constNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))

@[reducible] noncomputable def ec33358_15031_1_7 :
    Add.{0} Nat :=
  @AddCommMagma.toAdd.{0} Nat (@AddCommSemigroup.toAddCommMagma.{0} Nat (@AddCommMonoid.toAddCommSemigroup.{0} Nat Nat.instAddCommMonoid))

@[reducible] noncomputable def ec33358_15031_1_8 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec33358_15031_1_6

@[reducible] noncomputable def ec33358_15031_1_9 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lam ec33358_15031_1_8

@[reducible] noncomputable def ec33358_15031_1_10 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_15031_1_9

@[reducible] noncomputable def ec33358_15031_1_11 :
    Zero.{0} Nat :=
  @AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid)))

@[reducible] noncomputable def ec33358_15031_1_12 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (@Zero.toOfNat0.{0} Nat ec33358_15031_1_11)

@[reducible] noncomputable def ec33358_15031_1_13 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.constNat ec33358_15031_1_12

@[reducible] noncomputable def ec33358_15031_1_14 :
    (Nat → Nat → Nat) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.getE.{1} (Nat → Nat → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (x : Nat) ↦ Nat → Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{1, 0} Nat (fun (y : Nat) ↦ Nat) OAI.NumberTheory.Transcendence.Effective.repNat fun (x : Nat) ↦ OAI.NumberTheory.Transcendence.Effective.repNat)

@[reducible] noncomputable def ec33358_15031_1_16.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{0} (Nonempty.{ec_u_2 + 1} α) fun (x : Nonempty.{ec_u_2 + 1} α) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate.{ec_u_2 + 1} α inst) (@OAI.NumberTheory.Transcendence.Effective.eSome.{ec_u_2 + 1} α fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} α inst x)

@[reducible] noncomputable def ec33358_15031_1_20 :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  ec33358_15031_1_14 fun (x y : Nat) ↦ ec33358_15031_1_5 (@instHAdd.{0} Nat instAddNat) x y

@[reducible] noncomputable def ec33358_15031_1_22 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_15031_1_20 OAI.NumberTheory.Transcendence.Effective.eff_nat_add

@[reducible] noncomputable def ec33358_15031_1_25 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.pair ec33358_15031_1_13 ec33358_15031_1_22

@[reducible] noncomputable def ec33358_15031_1_26 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift ec33358_15031_1_25

@[reducible] noncomputable def ec33358_15031_1_42.{ec_u_1, ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (R : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} R) fun [inst : Semiring.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (M : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (AddCommMonoid.{ec_u_1} M) fun [inst_1 : AddCommMonoid.{ec_u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@Module.{ec_u_1, ec_u_1} R M inst inst_1) fun [inst_3 : @Module.{ec_u_1, ec_u_1} R M inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (S : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} S) fun [inst_4 : Semiring.{ec_u_1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (N : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (AddCommMonoid.{max ec_u_1 ec_u_2} N) fun [inst_5 : AddCommMonoid.{max ec_u_1 ec_u_2} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} N) fun [inst_6 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@Module.{ec_u_1, max ec_u_1 ec_u_2} S N inst_4 inst_5) fun [inst_7 : @Module.{ec_u_1, max ec_u_1 ec_u_2} S N inst_4 inst_5] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) fun (σ : @RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 inst_2 inst_6 σ) fun (f : @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (M → N) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, max ec_u_1 ec_u_2} M (fun (a : M) ↦ N) inst_2 fun (x : M) ↦ inst_6) (@DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) M (fun (x : M) ↦ N) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 σ) f)

@[reducible] noncomputable def ec33358_15031_1_43.{ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (R : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} R) fun [inst : Semiring.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (M : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (AddCommMonoid.{ec_u_1} M) fun [inst_1 : AddCommMonoid.{ec_u_1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M) fun [inst_2 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} M] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@Module.{ec_u_1, ec_u_1} R M inst inst_1) fun [inst_3 : @Module.{ec_u_1, ec_u_1} R M inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (S : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (Semiring.{ec_u_1} S) fun [inst_4 : Semiring.{ec_u_1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (N : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (AddCommMonoid.{ec_u_1} N) fun [inst_5 : AddCommMonoid.{ec_u_1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} N) fun [inst_6 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} N] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@Module.{ec_u_1, ec_u_1} S N inst_4 inst_5) fun [inst_7 : @Module.{ec_u_1, ec_u_1} S N inst_4 inst_5] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (@RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) fun (σ : @RingHom.{ec_u_1, ec_u_1} R S (@Semiring.toNonAssocSemiring.{ec_u_1} R inst) (@Semiring.toNonAssocSemiring.{ec_u_1} S inst_4)) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) (@OAI.NumberTheory.Transcendence.Effective.repLinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 inst_2 inst_6 σ) fun (f : @LinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} (M → N) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, ec_u_1} M (fun (a : M) ↦ N) inst_2 fun (x : M) ↦ inst_6) (@DFunLike.coe.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R S inst inst_4 σ M N inst_1 inst_5 inst_3 inst_7) M (fun (x : M) ↦ N) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R S M N inst inst_4 inst_1 inst_5 inst_3 inst_7 σ) f)

@[reducible] noncomputable def ec33358_15031_1_75.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} σ h

@[reducible] noncomputable def ec33358_15031_1_76.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_15031_1_77.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{ec_u_1 + 1} R h

@[reducible] noncomputable def ec33358_15031_1_78.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.enumerate.{ec_u_2 + 1} σ h

@[reducible] noncomputable def ec33358_15031_1_79.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.decEqE.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_80.{ec_u_2} :
    (σ : Type ec_u_2) → (inst : Zero.{0} Nat) → σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat inst :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.single.{ec_u_2, 0} σ Nat

@[reducible] noncomputable def ec33358_15031_1_81.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → Inhabited.{ec_u_2 + 1} σ :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ @Unique.instInhabited.{ec_u_2 + 1} σ h

@[reducible] noncomputable def ec33358_15031_1_82.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_83.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, ec_u_1} R R h (@CommSemiring.toSemiring.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Algebra.id.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_84.{ec_u_2} :
    (σ : Type ec_u_2) → (inst : Zero.{0} Nat) → FunLike.{ec_u_2 + 1, ec_u_2 + 1, 1} (@Finsupp.{ec_u_2, 0} σ Nat inst) σ Nat :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instFunLike.{ec_u_2, 0} σ Nat

@[reducible] noncomputable def ec33358_15031_1_85.{ec_u_2} :
    (σ : Type ec_u_2) → AddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_15031_1_86.{ec_u_2} :
    (σ : Type ec_u_2) → FunLike.{ec_u_2 + 1, ec_u_2 + 1, 1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) σ Nat :=
  fun (σ : Type ec_u_2) ↦ ec33358_15031_1_84.{ec_u_2} σ ec33358_15031_1_0

@[reducible] noncomputable def ec33358_15031_1_87.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.monomial.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_88.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : σ) ↦ ec33358_15031_1_75.{ec_u_2} σ h x

@[reducible] noncomputable def ec33358_15031_1_89.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toModule.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_90.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_91.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, ec_u_1} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Polynomial.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@Polynomial.semiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@Polynomial.algebraOfAlgebra.{ec_u_1, ec_u_1} R R h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ @MvPolynomial.uniqueAlgEquiv.{ec_u_1, ec_u_2} R h σ h_1

@[reducible] noncomputable def ec33358_15031_1_92.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Zero.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.instZero.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_93.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Nat → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toAddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.semiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) (@Semiring.toModule.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.module.{ec_u_1, ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) R (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.monomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_94.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Semiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.semiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_95.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → σ :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ @Inhabited.default.{ec_u_2 + 1} σ (ec33358_15031_1_81.{ec_u_2} σ h)

@[reducible] noncomputable def ec33358_15031_1_96.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)

@[reducible] noncomputable def ec33358_15031_1_99.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Zero.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) → OfNat.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (nat_lit 0) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Zero.toOfNat0.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_15031_1_100.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → {β : @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) → Type ec_u_1} → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) → ((x : @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} ((x : @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) → β x) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_15031_1_101.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.eSome.{ec_u_2 + 1} σ (ec33358_15031_1_88.{ec_u_2} σ h)

@[reducible] noncomputable def ec33358_15031_1_102.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_15031_1_103.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → OfNat.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (nat_lit 0) → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @OfNat.ofNat.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (nat_lit 0)

@[reducible] noncomputable def ec33358_15031_1_104.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Unique.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_75.{ec_u_2} σ h (ec33358_15031_1_95.{ec_u_2} σ h_1)

@[reducible] noncomputable def ec33358_15031_1_105.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_11 :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_80.{ec_u_2} σ ec33358_15031_1_11 (ec33358_15031_1_95.{ec_u_2} σ h)

@[reducible] noncomputable def ec33358_15031_1_106.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_108.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → (σ → Nat) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} (σ → Nat) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, 0} σ (fun (a : σ) ↦ Nat) h fun (x : σ) ↦ OAI.NumberTheory.Transcendence.Effective.repNat)

@[reducible] noncomputable def ec33358_15031_1_109.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, ec_u_1} R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) h (@Polynomial.semiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.algebraOfAlgebra.{ec_u_1, ec_u_1} R R h (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_83.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_111.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toAddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_94.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_113.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_94.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_115.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_11 → σ → Nat :=
  fun (σ : Type ec_u_2) ↦ @DFunLike.coe.{ec_u_2 + 1, ec_u_2 + 1, 1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_11) σ (fun (x : σ) ↦ Nat) (ec33358_15031_1_84.{ec_u_2} σ ec33358_15031_1_11)

@[reducible] noncomputable def ec33358_15031_1_116.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0 → σ → Nat :=
  fun (σ : Type ec_u_2) ↦ @DFunLike.coe.{ec_u_2 + 1, ec_u_2 + 1, 1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) σ (fun (x : σ) ↦ Nat) (ec33358_15031_1_86.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_15031_1_118.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_85.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_15031_1_119.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonUnitalNonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.nonUnitalNonAssocSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h) (@Finsupp.instAdd.{ec_u_2, 0} σ Nat ec33358_15031_1_4)

@[reducible] noncomputable def ec33358_15031_1_120.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.nonAssocSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h) (@Finsupp.instAddZeroClass.{ec_u_2, 0} σ Nat ec33358_15031_1_4)

@[reducible] noncomputable def ec33358_15031_1_121.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.semiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.module.{ec_u_1, ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_89.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_123.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → NonUnitalNonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @NonAssocSemiring.toNonUnitalNonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_113.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_124.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → MulZeroOneClass.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @NonAssocSemiring.toMulZeroOneClass.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_113.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_125.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → MulZeroOneClass.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @NonAssocSemiring.toMulZeroOneClass.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_120.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_15031_1_126.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_85.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) h (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_83.{ec_u_1} R h) (ec33358_15031_1_85.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_15031_1_127.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_103.{ec_u_1} R h (ec33358_15031_1_99.{ec_u_1} R h (ec33358_15031_1_92.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_15031_1_128.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @NonUnitalNonAssocSemiring.toAddCommMonoid.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_119.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_15031_1_129.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_82.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_89.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_131.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Distrib.toAdd.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@instDistribOfSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_15031_1_132.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MulZeroClass.toZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@instMulZeroClassOfSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_15031_1_133.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @NonUnitalNonAssocSemiring.toAddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_123.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_134.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → AddMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidWithOne.toAddMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@AddCommMonoidWithOne.toAddMonoidWithOne.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@NonAssocSemiring.toAddCommMonoidWithOne.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_113.{ec_u_1} R h)))

@[reducible] noncomputable def ec33358_15031_1_135.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OfNat.ofNat.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (nat_lit 0) (@Zero.toOfNat0.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_132.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_15031_1_137.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Add.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @AddSemigroup.toAdd.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@AddMonoid.toAddSemigroup.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_134.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_15031_1_139.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Zero.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @AddZero.toZero.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@AddZeroClass.toAddZero.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@AddMonoid.toAddZeroClass.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_134.{ec_u_1} R h)))

@[reducible] noncomputable def ec33358_15031_1_141.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → FunLike.{max ((max ec_u_1 ec_u_2) + 1) (ec_u_1 + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_102.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_106.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_129.{ec_u_1, ec_u_2} R σ h)) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_106.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_129.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_102.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_142.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → FunLike.{max ((max ec_u_1 ec_u_2) + 1) (ec_u_1 + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@AlgEquiv.{ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_15031_1_94.{ec_u_1} R h) (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_109.{ec_u_1} R h) (ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AlgEquiv.instFunLike.{ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_15031_1_94.{ec_u_1} R h) (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_109.{ec_u_1} R h) (ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_15031_1_143.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → FunLike.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), (max ec_u_1 ec_u_2) + 1, ec_u_1 + 1} (@AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, ec_u_1} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) h (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_94.{ec_u_1} R h) (ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_109.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AlgEquiv.instFunLike.{ec_u_1, max ec_u_1 ec_u_2, ec_u_1} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) h (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_94.{ec_u_1} R h) (ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_109.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_15031_1_144.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → @AlgEquiv.{ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_15031_1_94.{ec_u_1} R h) (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_109.{ec_u_1} R h) (ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ @AlgEquiv.symm.{ec_u_1, max ec_u_1 ec_u_2, ec_u_1} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) h (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_94.{ec_u_1} R h) (ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_109.{ec_u_1} R h) (ec33358_15031_1_91.{ec_u_1, ec_u_2} R σ h h_1)

@[reducible] noncomputable def ec33358_15031_1_147.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_102.{ec_u_1} R h) R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_111.{ec_u_1} R h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_121.{ec_u_1} R h) → R → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @DFunLike.coe.{ec_u_1 + 1, ec_u_1 + 1, ec_u_1 + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_102.{ec_u_1} R h) R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_111.{ec_u_1} R h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_121.{ec_u_1} R h)) R (fun (x : R) ↦ @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R R R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_111.{ec_u_1} R h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_121.{ec_u_1} R h) (ec33358_15031_1_102.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_15031_1_148.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_102.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_106.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_129.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @DFunLike.coe.{max (ec_u_2 + 1) (ec_u_1 + 1), ec_u_1 + 1, max (ec_u_2 + 1) (ec_u_1 + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_102.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_106.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_129.{ec_u_1, ec_u_2} R σ h)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@LinearMap.instFunLike.{ec_u_1, ec_u_1, ec_u_1, max ec_u_2 ec_u_1} R R R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_106.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_129.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_102.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_15031_1_149.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ @DFunLike.coe.{max (ec_u_1 + 1) (ec_u_2 + 1), max (ec_u_1 + 1) (ec_u_2 + 1), ec_u_1 + 1} (@AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, ec_u_1} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) h (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_94.{ec_u_1} R h) (ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_109.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (fun (x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_143.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_91.{ec_u_1, ec_u_2} R σ h h_1)

@[reducible] noncomputable def ec33358_15031_1_155.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ @DFunLike.coe.{max (ec_u_1 + 1) (ec_u_2 + 1), ec_u_1 + 1, max (ec_u_1 + 1) (ec_u_2 + 1)} (@AlgEquiv.{ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_15031_1_94.{ec_u_1} R h) (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_109.{ec_u_1} R h) (ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (fun (x : @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_142.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_144.{ec_u_1, ec_u_2} R σ h h_1)

@[reducible] noncomputable def ec33358_15031_1_162.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Prod.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ @Prod.mk.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@DFunLike.coe.{max ((max ec_u_1 ec_u_2) + 1) (ec_u_1 + 1), (max ec_u_1 ec_u_2) + 1, ec_u_1 + 1} (@AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, ec_u_1} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) h (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_94.{ec_u_1} R h) (ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_109.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (fun (x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_143.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_91.{ec_u_1, ec_u_2} R σ h h_1)) (@DFunLike.coe.{max ((max ec_u_1 ec_u_2) + 1) (ec_u_1 + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@AlgEquiv.{ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_15031_1_94.{ec_u_1} R h) (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_109.{ec_u_1} R h) (ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (fun (x : @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_142.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_144.{ec_u_1, ec_u_2} R σ h h_1))

@[reducible] noncomputable def ec33358_15031_1_167.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Zero.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_139.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_168.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → {β : @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) → Type ec_u_1} → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) → ((x : @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} ((x : @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) → β x) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_15031_1_100.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_169.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_82.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_170.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → (R → OAI.NumberTheory.Transcendence.Effective.ETask) → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_15031_1_77.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_171.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_101.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_172.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_113.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_173.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_78.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_174 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_15031_1_175.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Add.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_137.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_177.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_79.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_178.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.semiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_121.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_179.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → NonUnitalNonAssocSemiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_123.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_181.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Nat → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toAddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.semiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) (@Semiring.toModule.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.module.{ec_u_1, ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) R (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_93.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_182.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → MulZeroOneClass.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_124.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_183.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_102.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_184.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_11 :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_105.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_185.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_75.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_187.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, ec_u_1} R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) h (@Polynomial.semiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_109.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_188.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Semiring.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_94.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_189.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_89.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_191.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → σ :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_95.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_192.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_15031_1_76.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_193.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_102.{ec_u_1} R h) R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_111.{ec_u_1} R h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_121.{ec_u_1} R h) → R → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_147.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_194.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_90.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_195.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_133.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_196.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_111.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_199.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → FunLike.{max ((max ec_u_1 ec_u_2) + 1) (ec_u_1 + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_102.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_106.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_129.{ec_u_1, ec_u_2} R σ h)) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_141.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_200.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_131.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_203.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_128.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_206.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_209.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → FunLike.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), (max ec_u_1 ec_u_2) + 1, ec_u_1 + 1} (@AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, ec_u_1} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) h (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_94.{ec_u_1} R h) (ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_109.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_143.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_211.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_87.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_212.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_82.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_129.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_213.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → MulZeroOneClass.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_125.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_214.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_85.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_215.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_102.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_106.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_129.{ec_u_1, ec_u_2} R σ h) → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_148.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_216 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_15031_1_174 token)

@[reducible] noncomputable def ec33358_15031_1_217.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → FunLike.{max ((max ec_u_1 ec_u_2) + 1) (ec_u_1 + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@AlgEquiv.{ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_15031_1_94.{ec_u_1} R h) (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_109.{ec_u_1} R h) (ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_142.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_218.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonUnitalNonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_119.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_219.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_106.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_220.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Unique.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_104.{ec_u_2} σ h h_1

@[reducible] noncomputable def ec33358_15031_1_222.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_132.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_223.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_120.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_224.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, ec_u_1} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Polynomial.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@Polynomial.semiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@Polynomial.algebraOfAlgebra.{ec_u_1, ec_u_1} R R h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_91.{ec_u_1, ec_u_2} R σ h h_1

@[reducible] noncomputable def ec33358_15031_1_225.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → @AlgEquiv.{ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (ec33358_15031_1_94.{ec_u_1} R h) (ec33358_15031_1_118.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_109.{ec_u_1} R h) (ec33358_15031_1_126.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_144.{ec_u_1, ec_u_2} R σ h h_1

@[reducible] noncomputable def ec33358_15031_1_228.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_149.{ec_u_1, ec_u_2} R σ h h_1

@[reducible] noncomputable def ec33358_15031_1_229.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_155.{ec_u_1, ec_u_2} R σ h h_1

@[reducible] noncomputable def ec33358_15031_1_254.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → σ :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_191.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_255.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_189.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_256.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.semiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_178.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_257.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0 → σ → Nat :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) ↦ ec33358_15031_1_115.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_15031_1_258.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_173.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_259.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_15031_1_192.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_260.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_194.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_262.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_183.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_263.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_171.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_264.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_185.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_265.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_169.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_266.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_196.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_267.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_177.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_269.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Unique.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_220.{ec_u_2} σ h h_1

@[reducible] noncomputable def ec33358_15031_1_276.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0 → Nat :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) ↦ ec33358_15031_1_116.{ec_u_2} σ m (ec33358_15031_1_254.{ec_u_2} σ h)

@[reducible] noncomputable def ec33358_15031_1_277.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0 → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toAddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.semiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) (@Semiring.toModule.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.module.{ec_u_1, ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) R (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) ↦ ec33358_15031_1_181.{ec_u_1} R h (ec33358_15031_1_276.{ec_u_2} σ h_1 m)

@[reducible] noncomputable def ec33358_15031_1_278.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0 → R → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) ↦ ec33358_15031_1_193.{ec_u_1} R h (ec33358_15031_1_277.{ec_u_1, ec_u_2} R σ h h_1 m)

@[reducible] noncomputable def ec33358_15031_1_280.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → σ :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_254.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_282.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_267.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_283.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_263.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_284 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_15031_1_216 token token_1

@[reducible] noncomputable def ec33358_15031_1_285.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_265.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_286.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0 → σ → Nat :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) ↦ ec33358_15031_1_257.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_15031_1_287.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_264.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_288.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_258.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_293.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_15031_1_259.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_15031_1_294 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_15031_1_284 token token_1)

@[reducible] noncomputable def ec33358_15031_1_295.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Unique.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_269.{ec_u_2} σ h h_1

@[reducible] noncomputable def ec33358_15031_1_296.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0 → Nat :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) ↦ ec33358_15031_1_276.{ec_u_2} σ h m

@[reducible] noncomputable def ec33358_15031_1_300.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0 → R → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) ↦ ec33358_15031_1_278.{ec_u_1, ec_u_2} R σ h h_1 m

@[reducible] noncomputable def ec33358_15031_1_304.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_282.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_305.{ec_u_2} :
    (σ : Type ec_u_2) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0 → σ → Nat :=
  fun (σ : Type ec_u_2) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) ↦ ec33358_15031_1_286.{ec_u_2} σ m

@[reducible] noncomputable def ec33358_15031_1_307.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_288.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_308.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_283.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_310.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_285.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_311.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → σ :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_280.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_312 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_15031_1_284 token token_1

@[reducible] noncomputable def ec33358_15031_1_313.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_287.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_314 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_15031_1_294 token token_1 token_2

@[reducible] noncomputable def ec33358_15031_1_315.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Unique.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_295.{ec_u_2} σ h h_1

@[reducible] noncomputable def ec33358_15031_1_318.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_15031_1_293.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_15031_1_321.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0 → Nat :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) (m : @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) ↦ ec33358_15031_1_296.{ec_u_2} σ h m

@[reducible] noncomputable def ec33358_15031_1_325.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_313.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_326.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : σ) ↦ ec33358_15031_1_325.{ec_u_2} σ h x

@[reducible] noncomputable def ec33358_15031_1_327 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_15031_1_216 token token_1

@[reducible] noncomputable def ec33358_15031_1_328 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_15031_1_327 token token_1)

@[reducible] noncomputable def ec33358_15031_1_329.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (y : σ) ↦ ec33358_15031_1_325.{ec_u_2} σ h y

@[reducible] noncomputable def ec33358_15031_1_330.{ec_u_2} :
    (σ : Type ec_u_2) → σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (x y : σ) ↦ ec33358_15031_1_2 (@Eq.{ec_u_2 + 1} σ x y)

@[reducible] noncomputable def ec33358_15031_1_331 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_15031_1_328 token token_1 token_2

@[reducible] noncomputable def ec33358_15031_1_332.{ec_u_2} :
    (σ : Type ec_u_2) → σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (x y : σ) ↦ ec33358_15031_1_330.{ec_u_2} σ x y

@[reducible] noncomputable def ec33358_15031_1_333.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_313.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_334.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → σ :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_311.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_335.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : σ) ↦ ec33358_15031_1_333.{ec_u_2} σ h x

@[reducible] noncomputable def ec33358_15031_1_336.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_171.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_337.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_185.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_339.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_173.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_340.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ ec33358_15031_1_192.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_341.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_194.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_342.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_102.{ec_u_1} R h) R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_111.{ec_u_1} R h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_121.{ec_u_1} R h) → R → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_193.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_343.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_189.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_344.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_183.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_345.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Nat → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toAddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.semiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) (@Semiring.toModule.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.module.{ec_u_1, ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) R (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_181.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_346.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_11 :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_184.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_347.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_169.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_348.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → σ :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_191.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_349.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → FunLike.{max ((max ec_u_1 ec_u_2) + 1) (ec_u_1 + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_102.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_106.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_129.{ec_u_1, ec_u_2} R σ h)) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_199.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_350.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Unique.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_220.{ec_u_2} σ h h_1

@[reducible] noncomputable def ec33358_15031_1_351.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_82.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_212.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_352.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_219.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_354.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_229.{ec_u_1, ec_u_2} R σ h h_1

@[reducible] noncomputable def ec33358_15031_1_359.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Nat → R → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (n : Nat) ↦ ec33358_15031_1_342.{ec_u_1} R h (ec33358_15031_1_345.{ec_u_1} R h n)

@[reducible] noncomputable def ec33358_15031_1_360.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0 :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) (n : Nat) ↦ ec33358_15031_1_80.{ec_u_2} σ ec33358_15031_1_0 (ec33358_15031_1_348.{ec_u_2} σ h) n

@[reducible] noncomputable def ec33358_15031_1_361.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) ↦ ec33358_15031_1_211.{ec_u_1, ec_u_2} R σ h (ec33358_15031_1_360.{ec_u_2} σ h_1 n)

@[reducible] noncomputable def ec33358_15031_1_362.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) ↦ @DFunLike.coe.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1), ec_u_1 + 1, (max ec_u_1 ec_u_2) + 1} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_15031_1_347.{ec_u_1} R h) (ec33358_15031_1_347.{ec_u_1} R h) (ec33358_15031_1_344.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_341.{ec_u_1} R h) (ec33358_15031_1_352.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_343.{ec_u_1} R h) (ec33358_15031_1_351.{ec_u_1, ec_u_2} R σ h)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_349.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_361.{ec_u_1, ec_u_2} R σ h h_1 n)

@[reducible] noncomputable def ec33358_15031_1_363.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_336.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_364.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_339.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_365.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → σ :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_348.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_366.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_343.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_367.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_102.{ec_u_1} R h) R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_90.{ec_u_1} R h) (ec33358_15031_1_111.{ec_u_1} R h) (ec33358_15031_1_89.{ec_u_1} R h) (ec33358_15031_1_121.{ec_u_1} R h) → R → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_342.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_369.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_11 :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_346.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_370.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_344.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_371.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_347.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_372.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_337.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_373.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → Nat → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (ec33358_15031_1_82.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) R (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toAddCommMonoid.{ec_u_1} (@Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.semiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) (@Semiring.toModule.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Polynomial.module.{ec_u_1, ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) R (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_345.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_374 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_15031_1_216 token token_1

@[reducible] noncomputable def ec33358_15031_1_375.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_341.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_376.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_15031_1_340.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_15031_1_377.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_82.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_351.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_378.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_352.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_379.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0 :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) (n : Nat) ↦ ec33358_15031_1_360.{ec_u_2} σ h n

@[reducible] noncomputable def ec33358_15031_1_380.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Unique.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_350.{ec_u_2} σ h h_1

@[reducible] noncomputable def ec33358_15031_1_382 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore (ec33358_15031_1_374 token token_1)

@[reducible] noncomputable def ec33358_15031_1_383.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → @Polynomial.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_354.{ec_u_1, ec_u_2} R σ h h_1

@[reducible] noncomputable def ec33358_15031_1_386.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) ↦ ec33358_15031_1_361.{ec_u_1, ec_u_2} R σ h h_1 n

@[reducible] noncomputable def ec33358_15031_1_389.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) ↦ ec33358_15031_1_362.{ec_u_1, ec_u_2} R σ h h_1 n

@[reducible] noncomputable def ec33358_15031_1_390.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) (r : R) ↦ ec33358_15031_1_383.{ec_u_1, ec_u_2} R σ h h_1 (ec33358_15031_1_359.{ec_u_1} R h n r)

@[reducible] noncomputable def ec33358_15031_1_391.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) (r : R) ↦ ec33358_15031_1_215.{ec_u_1, ec_u_2} R σ h (ec33358_15031_1_386.{ec_u_1, ec_u_2} R σ h h_1 n) r

@[reducible] noncomputable def ec33358_15031_1_393.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) (r : R) ↦ ec33358_15031_1_383.{ec_u_1, ec_u_2} R σ h h_1 (ec33358_15031_1_367.{ec_u_1} R h (ec33358_15031_1_373.{ec_u_1} R h (ec33358_15031_1_116.{ec_u_2} σ (ec33358_15031_1_379.{ec_u_2} σ h_1 n) (ec33358_15031_1_365.{ec_u_2} σ h_1))) r)

@[reducible] noncomputable def ec33358_15031_1_394.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) (r : R) ↦ @DFunLike.coe.{max (ec_u_1 + 1) (ec_u_2 + 1), ec_u_1 + 1, max (ec_u_1 + 1) (ec_u_2 + 1)} (@LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (ec33358_15031_1_371.{ec_u_1} R h) (ec33358_15031_1_371.{ec_u_1} R h) (ec33358_15031_1_370.{ec_u_1} R h) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_375.{ec_u_1} R h) (ec33358_15031_1_378.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_366.{ec_u_1} R h) (ec33358_15031_1_377.{ec_u_1, ec_u_2} R σ h)) R (fun (x : R) ↦ @MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_15031_1_349.{ec_u_1, ec_u_2} R σ h) (ec33358_15031_1_386.{ec_u_1, ec_u_2} R σ h h_1 n) r

@[reducible] noncomputable def ec33358_15031_1_395.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, ec_u_1} R R (ec33358_15031_1_82.{ec_u_1} R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_366.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_396.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → AddCommMonoid.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_375.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_397.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_363.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_398.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_371.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_399 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_15031_1_374 token token_1

@[reducible] noncomputable def ec33358_15031_1_400.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → σ :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_365.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_401.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_11 :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_369.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_402.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_370.{ec_u_1} R h

@[reducible] noncomputable def ec33358_15031_1_404.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_364.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_405.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_372.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_406.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → AddCommMonoid.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_378.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_407.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Unique.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (h_1 : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_380.{ec_u_2} σ h h_1

@[reducible] noncomputable def ec33358_15031_1_408.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Module.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) (ec33358_15031_1_82.{ec_u_1} R h) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0) (ec33358_15031_1_82.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_15031_1_377.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_15031_1_409 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token token_1 token_2 : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ ec33358_15031_1_382 token token_1 token_2

@[reducible] noncomputable def ec33358_15031_1_410.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → Nat → @Finsupp.{ec_u_2, 0} σ Nat ec33358_15031_1_0 :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) (n : Nat) ↦ ec33358_15031_1_379.{ec_u_2} σ h n

@[reducible] noncomputable def ec33358_15031_1_412.{ec_u_1} :
    (R : Type ec_u_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) (r : R) ↦ ec33358_15031_1_376.{ec_u_1} R h r

@[reducible] noncomputable def ec33358_15031_1_418.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) ↦ ec33358_15031_1_389.{ec_u_1, ec_u_2} R σ h h_1 n

@[reducible] noncomputable def ec33358_15031_1_420.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → @LinearMap.{ec_u_1, ec_u_1, ec_u_1, max ec_u_1 ec_u_2} R R (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@RingHom.id.{ec_u_1} R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Semiring.toAddCommMonoid.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instAddCommMonoid.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@AddMonoidAlgebra.instModule.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Semiring.toModule.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) ↦ ec33358_15031_1_386.{ec_u_1, ec_u_2} R σ h h_1 n

@[reducible] noncomputable def ec33358_15031_1_422.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) (r : R) ↦ ec33358_15031_1_394.{ec_u_1, ec_u_2} R σ h h_1 n r

@[reducible] noncomputable def ec33358_15031_1_423.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) (r : R) ↦ ec33358_15031_1_393.{ec_u_1, ec_u_2} R σ h h_1 n r

@[reducible] noncomputable def ec33358_15031_1_424.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) (r : R) ↦ ec33358_15031_1_390.{ec_u_1, ec_u_2} R σ h h_1 n r

@[reducible] noncomputable def ec33358_15031_1_425.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Unique.{ec_u_2 + 1} σ → Nat → R → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (h_1 : Unique.{ec_u_2 + 1} σ) (n : Nat) (r : R) ↦ ec33358_15031_1_391.{ec_u_1, ec_u_2} R σ h h_1 n r

@[reducible] noncomputable def ec33358_15031_1_426.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_405.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_427.{ec_u_2} :
    (σ : Type ec_u_2) → Unique.{ec_u_2 + 1} σ → σ :=
  fun (σ : Type ec_u_2) (h : Unique.{ec_u_2 + 1} σ) ↦ ec33358_15031_1_400.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_15031_1_428.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) (x : σ) ↦ ec33358_15031_1_426.{ec_u_2} σ h x

@[reducible] noncomputable def ec33358_17222_1_0 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_17222_1_1 :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  OAI.NumberTheory.Transcendence.Effective.EProg.lift (OAI.NumberTheory.Transcendence.Effective.EProg.first OAI.NumberTheory.Transcendence.Effective.EProg.here)

@[reducible] noncomputable def ec33358_17222_1_2 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

@[reducible] noncomputable def ec33358_17222_1_3.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} (Option.{ec_u_2} α) (@OAI.NumberTheory.Transcendence.Effective.repOption.{ec_u_2} α inst) (@Option.none.{ec_u_2} α)

@[reducible] noncomputable def ec33358_17222_1_4.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_17222_1_3.{ec_u_2} OAI.NumberTheory.Transcendence.Effective.can_none.{ec_u_2}

@[reducible] noncomputable def ec33358_17222_1_5.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} (α → Option.{ec_u_2} α) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, ec_u_2} α (fun (val : α) ↦ Option.{ec_u_2} α) inst fun (x : α) ↦ @OAI.NumberTheory.Transcendence.Effective.repOption.{ec_u_2} α inst) (@Option.some.{ec_u_2} α)

@[reducible] noncomputable def ec33358_17222_1_6.{ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.EProg :=
  @OAI.NumberTheory.Transcendence.Effective.Can.prog ec33358_17222_1_5.{ec_u_2} OAI.NumberTheory.Transcendence.Effective.can_some.{ec_u_2}

@[reducible] noncomputable def ec33358_17222_1_12.{ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (R : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (CommSemiring.{ec_u_1} R) fun [inst_1 : CommSemiring.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} (@RingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R inst_1)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R inst_1))) (@OAI.NumberTheory.Transcendence.Effective.repRingHom.{ec_u_1, ec_u_1} R R (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R inst_1)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R inst_1)) inst inst) (@Algebra.algebraMap.{ec_u_1, ec_u_1} R R inst_1 (@CommSemiring.toSemiring.{ec_u_1} R inst_1) (@Algebra.id.{ec_u_1} R inst_1))

@[reducible] noncomputable def ec33358_17222_1_18.{ec_u_2, ec_u_1} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 2} (Type ec_u_2) fun (α : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (β : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_2 + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{max (ec_u_2 + 1) ((max ec_u_1 ec_u_2) + 1)} (Option.{ec_u_2} α → β → (α → β) → β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, max ec_u_1 ec_u_2} (Option.{ec_u_2} α) (fun (a : Option.{ec_u_2} α) ↦ β → (α → β) → β) (@OAI.NumberTheory.Transcendence.Effective.repOption.{ec_u_2} α inst) fun (x : Option.{ec_u_2} α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} β (fun (a : β) ↦ (α → β) → β) inst_1 fun (x : β) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_2 + 1) ((max ec_u_1 ec_u_2) + 1), max ec_u_1 ec_u_2} (α → β) (fun (a : α → β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, max ec_u_1 ec_u_2} α (fun (a : α) ↦ β) inst fun (x : α) ↦ inst_1) fun (x : α → β) ↦ inst_1) (@Option.elim.{ec_u_2, (max ec_u_1 ec_u_2) + 1} α β)

@[reducible] noncomputable def ec33358_17222_1_21.{ec_u_1, ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (R : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (NonAssocSemiring.{max ec_u_1 ec_u_2} R) fun [inst : NonAssocSemiring.{max ec_u_1 ec_u_2} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} R) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (S : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (NonAssocSemiring.{max ec_u_1 ec_u_2} S) fun [inst_2 : NonAssocSemiring.{max ec_u_1 ec_u_2} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} S) fun [inst_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} S] ↦ @OAI.NumberTheory.Transcendence.Effective.eInput.{(max ec_u_1 ec_u_2) + 1} (@RingHom.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R S inst inst_2) (@OAI.NumberTheory.Transcendence.Effective.repRingHom.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R S inst inst_2 inst_1 inst_3) fun (f : @RingHom.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R S inst inst_2) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max ec_u_1 ec_u_2) + 1} (R → S) (@OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} R (fun (a : R) ↦ S) inst_1 fun (x : R) ↦ inst_3) (@DFunLike.coe.{(max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_2) + 1} (@RingHom.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R S inst inst_2) R (fun (x : R) ↦ S) (@RingHom.instFunLike.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R S inst inst_2) f)

@[reducible] noncomputable def ec33358_17222_1_80.{ec_u_1, ec_u_2} :
    OAI.NumberTheory.Transcendence.Effective.ETask :=
  @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 2} (Type ec_u_1) fun (R : Type ec_u_1) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{ec_u_1 + 1} (CommSemiring.{ec_u_1} R) fun [inst : CommSemiring.{ec_u_1} R] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (A : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (Semiring.{max ec_u_1 ec_u_2} A) fun [inst_1 : Semiring.{max ec_u_1 ec_u_2} A] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@Algebra.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1) fun [inst_2 : @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} A) fun [inst_3 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} A] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 2} (Type (max ec_u_1 ec_u_2)) fun (B : Type (max ec_u_1 ec_u_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (Semiring.{max ec_u_1 ec_u_2} B) fun [inst_4 : Semiring.{max ec_u_1 ec_u_2} B] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{max (ec_u_1 + 1) ((max ec_u_1 ec_u_2) + 1)} (@Algebra.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4) fun [inst_5 : @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll.{(max ec_u_1 ec_u_2) + 1} (OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} B) fun [inst_6 : OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} B] ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{(max ec_u_1 ec_u_2) + 1} ((f : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) → (g : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A inst inst_4 inst_1 inst_5 inst_2) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 f g) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 g f) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2) → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) (@OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) (fun (f : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) ↦ (g : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A inst inst_4 inst_1 inst_5 inst_2) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 f g) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 g f) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2) → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) (@OAI.NumberTheory.Transcendence.Effective.repAlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5 inst_3 inst_6) fun (x : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A inst inst_4 inst_1 inst_5 inst_2) (fun (g : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A inst inst_4 inst_1 inst_5 inst_2) ↦ @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 x g) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 g x) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2) → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) (@OAI.NumberTheory.Transcendence.Effective.repAlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A inst inst_4 inst_1 inst_5 inst_2 inst_6 inst_3) fun (x_1 : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A inst inst_4 inst_1 inst_5 inst_2) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{0, max ec_u_1 ec_u_2} (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 x x_1) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5)) (fun (h₁ : @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 x x_1) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5)) ↦ @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 x_1 x) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2) → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) (OAI.NumberTheory.Transcendence.Effective.repProof (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 x x_1) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5))) fun (x_2 : @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B B inst inst_4 inst_4 inst_5 inst_5) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R B A B inst inst_4 inst_1 inst_4 inst_5 inst_2 inst_5 x x_1) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R B inst inst_4 inst_5)) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{0, max ec_u_1 ec_u_2} (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 x_1 x) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2)) (fun (h₂ : @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 x_1 x) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2)) ↦ @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5) (OAI.NumberTheory.Transcendence.Effective.repProof (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 x_1 x) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2))) fun (x : @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A A inst inst_1 inst_1 inst_2 inst_2) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B A inst inst_1 inst_4 inst_1 inst_2 inst_5 inst_2 x_1 x) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R A inst inst_1 inst_2)) ↦ @OAI.NumberTheory.Transcendence.Effective.repAlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5 inst_3 inst_6) (@AlgEquiv.ofAlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R A B inst inst_1 inst_4 inst_2 inst_5)

@[reducible] noncomputable def ec33358_17222_1_94.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} σ h

@[reducible] noncomputable def ec33358_17222_1_95.{ec_u_1} :
    (R : Type ec_u_1) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, ec_u_1} R R h (@CommSemiring.toSemiring.{ec_u_1} R h) :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Algebra.id.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17222_1_96.{ec_u_2, ec_u_1} :
    (σ : Type ec_u_2) → {β : Option.{ec_u_2} σ → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (Option.{ec_u_2} σ) → ((x : Option.{ec_u_2} σ) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_2 + 1) ((max ec_u_1 ec_u_2) + 1)} ((x : Option.{ec_u_2} σ) → β x) :=
  fun (σ : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, max ec_u_1 ec_u_2} (Option.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_17222_1_97.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17222_1_98.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → {M : Type ec_u_2} → (inst : CommSemiring.{ec_u_1} R) → (inst_1 : Semiring.{ec_u_1} R) → @Algebra.{ec_u_1, ec_u_1} R R inst inst_1 → (inst_3 : AddMonoid.{ec_u_2} M) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R M inst_1) inst (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R M inst_1 inst_3) :=
  fun (R : Type ec_u_1) ↦ @AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R

@[reducible] noncomputable def ec33358_17222_1_99.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (Option.{ec_u_2} σ) :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.repOption.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_17222_1_101.{ec_u_2} :
    (σ : Type ec_u_2) → Zero.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instZero.{ec_u_2, 0} σ Nat ec33358_17222_1_2

@[reducible] noncomputable def ec33358_17222_1_103.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.X.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_104.{ec_u_2} :
    (σ : Type ec_u_2) → AddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_17222_1_105.{ec_u_2} :
    (σ : Type ec_u_2) → Add.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat ec33358_17222_1_0))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAdd.{ec_u_2, 0} σ Nat ec33358_17222_1_0

@[reducible] noncomputable def ec33358_17222_1_106.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → NonAssocSemiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{ec_u_1} R (ec33358_17222_1_97.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_17222_1_107.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Option.{ec_u_2} σ → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.X.{ec_u_1, ec_u_2} R (Option.{ec_u_2} σ) h

@[reducible] noncomputable def ec33358_17222_1_108.{ec_u_2} :
    (σ : Type ec_u_2) → Zero.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) → OfNat.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (nat_lit 0) :=
  fun (σ : Type ec_u_2) ↦ @Zero.toOfNat0.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2)

@[reducible] noncomputable def ec33358_17222_1_109.{ec_u_2} :
    (σ : Type ec_u_2) → {β : @Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2 → Type ec_u_2} → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) → ((x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} ((x : @Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) → β x) :=
  fun (σ : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2)

@[reducible] noncomputable def ec33358_17222_1_110.{ec_u_2} :
    (σ : Type ec_u_2) → AddMonoid.{ec_u_2} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid

@[reducible] noncomputable def ec33358_17222_1_111.{ec_u_2} :
    (σ : Type ec_u_2) → Add.{ec_u_2} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat ec33358_17222_1_0))) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instAdd.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_0

@[reducible] noncomputable def ec33358_17222_1_112.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} σ R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)

@[reducible] noncomputable def ec33358_17222_1_113.{ec_u_2} :
    (σ : Type ec_u_2) → Zero.{ec_u_2} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) :=
  fun (σ : Type ec_u_2) ↦ @Finsupp.instZero.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2

@[reducible] noncomputable def ec33358_17222_1_114.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (inst : Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)) → Semiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) inst) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)

@[reducible] noncomputable def ec33358_17222_1_115.{ec_u_2} :
    (σ : Type ec_u_2) → {β : @Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2 → Type ec_u_2} → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) → ((x : @Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} ((x : @Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) → β x) :=
  fun (σ : Type ec_u_2) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_2 + 1, ec_u_2} (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2)

@[reducible] noncomputable def ec33358_17222_1_116.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Option.{ec_u_2} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_2 + 1} (Option.{ec_u_2} σ) (ec33358_17222_1_99.{ec_u_2} σ h)

@[reducible] noncomputable def ec33358_17222_1_117.{ec_u_2} :
    (σ : Type ec_u_2) → OfNat.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (nat_lit 0) → @Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2 :=
  fun (σ : Type ec_u_2) ↦ @OfNat.ofNat.{ec_u_2} (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (nat_lit 0)

@[reducible] noncomputable def ec33358_17222_1_118.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) → ((x : @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h)

@[reducible] noncomputable def ec33358_17222_1_119.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (x : Nat) → OfNat.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) x → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OfNat.ofNat.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h)

@[reducible] noncomputable def ec33358_17222_1_121.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Mul.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @Distrib.toMul.{ec_u_1} R (@instDistribOfSemiring.{ec_u_1} R (ec33358_17222_1_97.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17222_1_122.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (inst : Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)) → @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h inst → @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) inst) h (@Polynomial.semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) inst) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.algebraOfAlgebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h

@[reducible] noncomputable def ec33358_17222_1_123.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_107.{ec_u_1, ec_u_2} R σ h (@Option.none.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_17222_1_124.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} σ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} σ Nat Nat.instAddMonoid)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.rename.{ec_u_2, ec_u_2, ec_u_1} σ (Option.{ec_u_2} σ) R h (@Option.some.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_17222_1_126.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h) → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_1 + 1) (ec_u_2 + 1)} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) → ((x : @AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{max (max (ec_u_1 + 1) (ec_u_2 + 1)) ((max ec_u_1 ec_u_2) + 1)} ((x : @AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_1 + 1) (ec_u_2 + 1), max ec_u_1 ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17222_1_127.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h) → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{max (ec_u_1 + 1) (ec_u_2 + 1)} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) → ((x : @AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{max (max (ec_u_1 + 1) (ec_u_2 + 1)) ((max ec_u_1 ec_u_2) + 1)} ((x : @AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{max (ec_u_1 + 1) (ec_u_2 + 1), max ec_u_1 ec_u_2} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17222_1_128.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → One.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidWithOne.toOne.{ec_u_1} R (@AddCommMonoidWithOne.toAddMonoidWithOne.{ec_u_1} R (@NonAssocSemiring.toAddCommMonoidWithOne.{ec_u_1} R (ec33358_17222_1_106.{ec_u_1} R h)))

@[reducible] noncomputable def ec33358_17222_1_129.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (@CommSemiring.toSemiring.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.commSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) h (@Finsupp.instAddCommMonoid.{ec_u_2, 0} σ Nat Nat.instAddCommMonoid)

@[reducible] noncomputable def ec33358_17222_1_131.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (inst : Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h)) → (inst_1 : Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h)) → (inst_2 : @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h inst) → (inst_3 : @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h inst_1) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h inst inst_1 inst_2 inst_3) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repAlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h

@[reducible] noncomputable def ec33358_17222_1_132.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_104.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_17222_1_133.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (@CommSemiring.toSemiring.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.commSemiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) h (@Finsupp.instAddCommMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddCommMonoid)

@[reducible] noncomputable def ec33358_17222_1_134.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_110.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_17222_1_135.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_136.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → CommSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.commSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_138.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_139.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.X.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_140.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_114.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_141.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_104.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_17222_1_98.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) h (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_95.{ec_u_1} R h) (ec33358_17222_1_104.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_17222_1_142.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @RingHom.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Semiring.toNonAssocSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Semiring.toNonAssocSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h))) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.C.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_143.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {β : @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) → Type (max ec_u_1 ec_u_2)} → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) → ((x : @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (β x)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} ((x : @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) → β x) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{(max ec_u_1 ec_u_2) + 1, max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_17222_1_144.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17222_1_133.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_145.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Mul.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) → HMul.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @instHMul.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_17222_1_146.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} R h_1 (@OfNat.ofNat.{ec_u_1} R (nat_lit 1) (@One.toOfNat1.{ec_u_1} R (ec33358_17222_1_128.{ec_u_1} R h)))

@[reducible] noncomputable def ec33358_17222_1_147.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) → NonAssocSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_17222_1_148.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @ec33358_17222_1_98.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) h (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_95.{ec_u_1} R h) (ec33358_17222_1_110.{ec_u_2} σ)

@[reducible] noncomputable def ec33358_17222_1_150.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (ec33358_17222_1_146.{ec_u_1} R h h_1)

@[reducible] noncomputable def ec33358_17222_1_151.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_135.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_114.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_135.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_153.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → {inst : Semiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h))} → @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h inst → @RingHom.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Semiring.toNonAssocSemiring.{ec_u_1} R (@CommSemiring.toSemiring.{ec_u_1} R h)) (@Semiring.toNonAssocSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) inst) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Algebra.algebraMap.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h

@[reducible] noncomputable def ec33358_17222_1_156.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Semiring.toNonAssocSemiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} σ Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_157.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Distrib.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @instDistribOfSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17222_1_144.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_158.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (inst : NonAssocSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h))) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{max ((max ec_u_1 ec_u_2) + 1) (ec_u_1 + 1)} (@RingHom.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_106.{ec_u_1} R h) inst) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repRingHom.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_106.{ec_u_1} R h)

@[reducible] noncomputable def ec33358_17222_1_160.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Distrib.toAdd.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17222_1_157.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_161.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MulZeroClass.toZero.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@instMulZeroClassOfSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17222_1_144.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_17222_1_162.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Mul.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Distrib.toMul.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17222_1_157.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_165.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_136.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_166.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} (R → R → R) (@OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, ec_u_1} R (fun (x : R) ↦ R → R) h_1 fun (x : R) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun.{ec_u_1 + 1, ec_u_1} R (fun (y : R) ↦ R) h_1 fun (x : R) ↦ h_1) fun (x y : R) ↦ @HMul.hMul.{ec_u_1, ec_u_1, ec_u_1} R R R (@instHMul.{ec_u_1} R (ec33358_17222_1_121.{ec_u_1} R h)) x y

@[reducible] noncomputable def ec33358_17222_1_167.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_147.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_168.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (@Polynomial.semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_122.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_141.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_169.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) (h_1 : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_1 + 1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.getE.{ec_u_1 + 1} (@RingHom.{ec_u_1, ec_u_1} R R (ec33358_17222_1_106.{ec_u_1} R h) (ec33358_17222_1_106.{ec_u_1} R h)) (@OAI.NumberTheory.Transcendence.Effective.repRingHom.{ec_u_1, ec_u_1} R R (ec33358_17222_1_106.{ec_u_1} R h) (ec33358_17222_1_106.{ec_u_1} R h) h_1 h_1) (@Algebra.algebraMap.{ec_u_1, ec_u_1} R R h (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_95.{ec_u_1} R h))

@[reducible] noncomputable def ec33358_17222_1_170.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_135.{ec_u_1, ec_u_2} R σ h)) h (@Polynomial.semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_135.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_122.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_135.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_141.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_171.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (inst : Semiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h))) → (inst_1 : @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h)) → (inst_2 : @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h inst) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) → OAI.NumberTheory.Transcendence.Effective.ERep.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) inst inst_1 inst_2) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @OAI.NumberTheory.Transcendence.Effective.repAlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_172.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_173.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → One.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AddMonoidWithOne.toOne.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@AddCommMonoidWithOne.toAddMonoidWithOne.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@NonAssocSemiring.toAddCommMonoidWithOne.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Semiring.toNonAssocSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17222_1_144.{ec_u_1, ec_u_2} R σ h))))

@[reducible] noncomputable def ec33358_17222_1_175.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → NonAssocSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_147.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_165.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_176.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Distrib.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @instDistribOfSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_165.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_177.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → HMul.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @HMul.hMul.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_17222_1_183.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Zero.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MulZeroClass.toZero.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@instMulZeroClassOfSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_165.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_17222_1_184.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Add.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Distrib.toAdd.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_176.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_185.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h)) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17222_1_133.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_141.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h))) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@Polynomial.semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h))) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17222_1_133.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.algebraOfAlgebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_141.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @Polynomial.aevalTower.{max ec_u_1 ec_u_2, ec_u_1, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_133.{ec_u_1, ec_u_2} R σ h) h (ec33358_17222_1_141.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_186.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (Option.{ec_u_2} σ → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_136.{ec_u_1, ec_u_2} R σ h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @MvPolynomial.aeval.{ec_u_1, max ec_u_1 ec_u_2, ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (Option.{ec_u_2} σ) h (ec33358_17222_1_136.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_187.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_188.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h))) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@Polynomial.semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h))) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17222_1_133.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.algebraOfAlgebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_141.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_185.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_124.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_189.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h))) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (@Polynomial.semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h))) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (ec33358_17222_1_133.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.algebraOfAlgebra.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) h (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_129.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_141.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_188.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_123.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_195.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_201.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @MvPolynomial.{ec_u_2, ec_u_1} σ R h → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @DFunLike.coe.{(max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_2) + 1, (max ec_u_1 ec_u_2) + 1} (@RingHom.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_138.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_167.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (fun (x : @MvPolynomial.{ec_u_2, ec_u_1} σ R h) ↦ @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@RingHom.instFunLike.{max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_138.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_167.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_142.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_202.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (s : σ) ↦ ec33358_17222_1_201.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_103.{ec_u_1, ec_u_2} R σ h s)

@[reducible] noncomputable def ec33358_17222_1_205.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Option.{ec_u_2} σ → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) (o : Option.{ec_u_2} σ) ↦ @Option.elim.{ec_u_2, max (ec_u_1 + 1) (ec_u_2 + 1)} σ (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) o (ec33358_17222_1_139.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_202.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_212.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_136.{ec_u_1, ec_u_2} R σ h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_186.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_205.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_214.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → (g : @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h)) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_212.{ec_u_1, ec_u_2} R σ h) g) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h)) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) g (ec33358_17222_1_212.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h)) → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AlgEquiv.ofAlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_212.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_216.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ @AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_212.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_217.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_212.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_189.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h)) → @Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.comp.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_189.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_212.{ec_u_1, ec_u_2} R σ h)) (@AlgHom.id.{ec_u_1, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h)) → @AlgEquiv.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_214.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_189.{ec_u_1, ec_u_2} R σ h)

@[reducible] noncomputable def ec33358_17222_1_221.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_195.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_189.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_212.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_172.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ OAI.NumberTheory.Transcendence.Effective.repProof (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) h (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_195.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_189.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_212.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_172.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_17222_1_222.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → OAI.NumberTheory.Transcendence.Effective.ERep.{0} (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_216.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_189.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_187.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ OAI.NumberTheory.Transcendence.Effective.repProof (@Eq.{(max ec_u_1 ec_u_2) + 1} (@AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_216.{ec_u_1, ec_u_2} R σ h (ec33358_17222_1_189.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_187.{ec_u_1, ec_u_2} R σ h))

@[reducible] noncomputable def ec33358_17222_1_225.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_226.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_227.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (@Polynomial.semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_228.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_229.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_148.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_230.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_1 ec_u_2} R (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (@Polynomial.semiring.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_231.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_232.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_140.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_233.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_229.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_234.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_231.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_235.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @Algebra.{ec_u_1, max ec_u_2 ec_u_1} R (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h) (ec33358_17222_1_110.{ec_u_2} σ)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_229.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_236.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_231.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_239.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_17222_1_94.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_17222_1_241.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} (Option.{ec_u_2} σ) :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_17222_1_99.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_17222_1_243 :
    OAI.NumberTheory.Transcendence.Effective.EToken → OAI.NumberTheory.Transcendence.Effective.EEnv :=
  fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) ↦ OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token

@[reducible] noncomputable def ec33358_17222_1_245.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → NonAssocSemiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_106.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17222_1_246.{ec_u_2} :
    (σ : Type ec_u_2) → OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ → Option.{ec_u_2} σ → OAI.NumberTheory.Transcendence.Effective.ETask :=
  fun (σ : Type ec_u_2) (h : OAI.NumberTheory.Transcendence.Effective.ERep.{ec_u_2 + 1} σ) ↦ ec33358_17222_1_116.{ec_u_2} σ h

@[reducible] noncomputable def ec33358_17222_1_249.{ec_u_1} :
    (R : Type ec_u_1) → CommSemiring.{ec_u_1} R → Semiring.{ec_u_1} R :=
  fun (R : Type ec_u_1) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_97.{ec_u_1} R h

@[reducible] noncomputable def ec33358_17222_1_251.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → Semiring.{max ec_u_2 ec_u_1} (@AddMonoidAlgebra.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat ec33358_17222_1_2) (ec33358_17222_1_97.{ec_u_1} R h)) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_134.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_252.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @MvPolynomial.{ec_u_2, ec_u_1} σ R h :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_103.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_254.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → @AlgHom.{ec_u_1, max ec_u_1 ec_u_2, max ec_u_1 ec_u_2} R (@MvPolynomial.{ec_u_2, ec_u_1} (Option.{ec_u_2} σ) R h) (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) h (@AddMonoidAlgebra.semiring.{ec_u_1, ec_u_2} R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (@CommSemiring.toSemiring.{max ec_u_1 ec_u_2} (@Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h)) (ec33358_17222_1_136.{ec_u_1, ec_u_2} R σ h)) (@AddMonoidAlgebra.algebra.{ec_u_1, ec_u_1, ec_u_2} R R (@Finsupp.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) h (@CommSemiring.toSemiring.{ec_u_1} R h) (@Algebra.id.{ec_u_1} R h) (@Finsupp.instAddMonoid.{ec_u_2, 0} (Option.{ec_u_2} σ) Nat Nat.instAddMonoid)) (ec33358_17222_1_168.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_212.{ec_u_1, ec_u_2} R σ h

@[reducible] noncomputable def ec33358_17222_1_257.{ec_u_1, ec_u_2} :
    (R : Type ec_u_1) → (σ : Type ec_u_2) → (h : CommSemiring.{ec_u_1} R) → σ → @Polynomial.{max ec_u_1 ec_u_2} (@MvPolynomial.{ec_u_2, ec_u_1} σ R h) (ec33358_17222_1_132.{ec_u_1, ec_u_2} R σ h) :=
  fun (R : Type ec_u_1) (σ : Type ec_u_2) (h : CommSemiring.{ec_u_1} R) ↦ ec33358_17222_1_202.{ec_u_1, ec_u_2} R σ h

end OAI.NumberTheory.Transcendence.Effective.Mv
end
end
end


