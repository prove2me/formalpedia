-- Prove2me | Definitions.hex_2f.hex_fe.Def_OAIQ844VE567
-- name    : OAIQ844VE567
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T07:21:35.192668+00:00
-- url     : https://prove2.me/theorems/2ffe9285-3273-553c-8d67-0fcd924b084e
-- title:
--   Definitions bundle OAIQ844VE567 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 429 declarations of OpenAI's Lean: 14 definitions and 415 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_239`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_271`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_280`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_290`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_292`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_347`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_367`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_395`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_417`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_497`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2524_1_556`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2642_1_72`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_306`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.ec91734_2864_1_532`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Obstruction_ElementaryTransport`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ElementaryTransport.lean), [`EffectiveVojta_Obstruction_TransportSchedule`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportSchedule.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE557`, `OAIQ844VE559`, `OAIQ844VE560`, `OAIQ844VE561` and `OAIQ844VE562` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ844VE574`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_d1.hex_3c.Def_OAIQ844VE557
import Definitions.hex_25.hex_d7.Def_OAIQ844VE559
import Definitions.hex_a2.hex_cc.Def_OAIQ844VE560
import Definitions.hex_2a.hex_18.Def_OAIQ844VE561
import Definitions.hex_58.hex_43.Def_OAIQ844VE562

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_ElementaryTransport
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary transport on padded encodings

A corrected Hermite move yields transports in both directions on
the padded lists, with congruence at every helper.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad

open ABC.Effective.Fold (Tiny reduceHom_reduce reduceHom_simple)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Decoder Real

variable {P : ProbeParameters} {C : Setup P} {L f : ℝ}
variable (b : Pad C L) (A : SamplingPattern C f)

attribute [local instance] s_ne_zero

theorem ec82752_1634_1_1674 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_1041 ec82752_1634_1_683) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1671 P (ec82752_1634_1_1260 P)

theorem ec82752_1634_1_1678 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.mul (Nat.succ (nat_lit 99)) ec82752_1634_1_1177) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1410 P ec82752_1634_1_1177 Bool.false (nat_lit 99) (ec82752_1634_1_1674 P)

theorem ec82752_1634_1_1693 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) ec82752_1634_1_1038 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_1184 ec82752_1634_1_1038) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1403 P ec82752_1634_1_1184 ec82752_1634_1_1038 Bool.false Bool.true (ec82752_1634_1_1678 P)

theorem ec82752_1634_1_1751 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) ec82752_1634_1_1264 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_1117 ec82752_1634_1_1264) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1403 P ec82752_1634_1_1117 ec82752_1634_1_1264 Bool.false Bool.true (ec82752_1634_1_1738 P)

theorem ec82752_1634_1_1839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_1184 ec82752_1634_1_1038) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1693 P (ec82752_1634_1_1821 P)

theorem ec82752_1634_1_1846 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_1117 ec82752_1634_1_1264) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1751 P (ec82752_1634_1_1839 P)

theorem ec82752_1634_1_1854 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec82752_1634_1_1401 P) (Nat.add ec82752_1634_1_1318 ec82752_1634_1_1320) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec82752_1634_1_1741 P (ec82752_1634_1_1846 P)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Pad
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportSchedule
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds along the geometric sequence of box scales

At scale `u` the allowance `costBound` is `(u/H)^(1/10000)`. On the interval
from `span P 387` to `20 * H / K` it is small enough for Hermite
interpolation and large enough for congruence correction. Its increase
in a single expansion step covers the square of its current value.
This bounds the sum of all previous transport costs.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC.Transport Expansion Real

variable (P : ProbeParameters)

namespace Range

variable {P} {u : ℝ} (h : Range P u)
include h

omit h in
@[reducible] noncomputable def ec91734_2524_1_239 :
    Nat :=
  ec91734_2524_1_207 (nat_lit 1)

omit h in
@[reducible] noncomputable def ec91734_2524_1_271 :
    Nat :=
  ec91734_2524_1_207 ec91734_2524_1_38

omit h in
@[reducible] noncomputable def ec91734_2524_1_280 :
    Nat :=
  ec91734_2524_1_207 ec91734_2524_1_79

omit h in
@[reducible] noncomputable def ec91734_2524_1_290 :
    Nat :=
  ec91734_2524_1_207 ec91734_2524_1_145

omit h in
@[reducible] noncomputable def ec91734_2524_1_292 :
    Nat :=
  Nat.mul (nat_lit 2) ec91734_2524_1_280

omit h in
@[reducible] noncomputable def ec91734_2524_1_347 :
    Nat :=
  Nat.add ec91734_2524_1_250 ec91734_2524_1_239

omit h in
@[reducible] noncomputable def ec91734_2524_1_367 :
    Nat :=
  Nat.add ec91734_2524_1_212 ec91734_2524_1_271

omit h in
@[reducible] noncomputable def ec91734_2524_1_395 :
    Nat :=
  Nat.add ec91734_2524_1_272 ec91734_2524_1_290

omit h in
@[reducible] noncomputable def ec91734_2524_1_417 :
    Nat :=
  Nat.add ec91734_2524_1_291 ec91734_2524_1_292

omit h in
@[reducible] noncomputable def ec91734_2524_1_497 :
    Nat :=
  Nat.add ec91734_2524_1_367 ec91734_2524_1_347

omit h in
@[reducible] noncomputable def ec91734_2524_1_556 :
    Nat :=
  Nat.add ec91734_2524_1_395 ec91734_2524_1_417

omit h in
theorem ec91734_2524_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_561 ec91734_2524_1_450) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2524_1_687 P u ((ec91734_2524_1_96 P u).2.2.2.2.2.2.2.2.2.2.1 ((ec91734_2524_1_96 P u).1 (@OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range.pos P u h) ((ec91734_2524_1_30 P).2.1 (ec91734_2524_1_511 P))))

omit h in
theorem ec91734_2524_1_696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2524_1_588) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2524_1_652 P u ec91734_2524_1_588 Bool.false (nat_lit 99) (ec91734_2524_1_688 P u h)

omit h in
theorem ec91734_2524_1_701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) ec91734_2524_1_605 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2524_1_648 P u) (Nat.add ec91734_2524_1_589 ec91734_2524_1_605) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (h : OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Range P u) ↦ ec91734_2524_1_654 P u ec91734_2524_1_589 ec91734_2524_1_605 Bool.false Bool.true (ec91734_2524_1_696 P u h)

omit h in
@[reducible] noncomputable def ec91734_2642_1_72 :
    Nat :=
  ec91734_2642_1_44 ec91734_2642_1_3

omit h in
theorem ec91734_2642_1_447 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2642_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_196) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_196 ec91734_2642_1_31 (ec91734_2642_1_418 P u) (ec91734_2642_1_445 P u)

omit h in
theorem ec91734_2642_1_455 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_136 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_194) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_194 (ec91734_2642_1_136 P) (ec91734_2642_1_412 P u) (ec91734_2642_1_449 P u)

omit h in
theorem ec91734_2642_1_457 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_136 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_194) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_194 (ec91734_2642_1_136 P) (ec91734_2642_1_412 P u) (ec91734_2642_1_449 P u)

omit h in
theorem ec91734_2642_1_459 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2642_1_136 P))) (Nat.mul (nat_lit 65536) ec91734_2642_1_278) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_428 P u (ec91734_2642_1_136 P) ec91734_2642_1_278 (nat_lit 65536) (ec91734_2642_1_457 P u)

omit h in
theorem ec91734_2642_1_464 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_131 P) ec91734_2642_1_64) ec91734_2642_1_302 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2642_1_136 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_131 P) ec91734_2642_1_64) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_279 ec91734_2642_1_302) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_436 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2642_1_136 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_131 P) ec91734_2642_1_64) ec91734_2642_1_279 ec91734_2642_1_302 (ec91734_2642_1_459 P u)

omit h in
theorem ec91734_2642_1_467 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_157 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_190 (ec91734_2642_1_157 P u) (ec91734_2642_1_409 P u) (ec91734_2642_1_462 P u)

omit h in
theorem ec91734_2642_1_468 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_157 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_190) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_190 (ec91734_2642_1_157 P u) (ec91734_2642_1_409 P u) (ec91734_2642_1_462 P u)

omit h in
theorem ec91734_2642_1_469 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2642_1_157 P u))) (Nat.mul (nat_lit 65536) ec91734_2642_1_273) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_428 P u (ec91734_2642_1_157 P u) ec91734_2642_1_273 (nat_lit 65536) (ec91734_2642_1_468 P u)

omit h in
theorem ec91734_2642_1_471 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_154 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_189) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_189 (ec91734_2642_1_154 P u) (ec91734_2642_1_408 P u) (ec91734_2642_1_466 P u)

omit h in
theorem ec91734_2642_1_473 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_154 P u) ec91734_2642_1_64) ec91734_2642_1_322 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2642_1_157 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_154 P u) ec91734_2642_1_64) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_274 ec91734_2642_1_322) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_436 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2642_1_157 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_154 P u) ec91734_2642_1_64) ec91734_2642_1_274 ec91734_2642_1_322 (ec91734_2642_1_469 P u)

omit h in
theorem ec91734_2642_1_474 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) ec91734_2642_1_64 ec91734_2642_1_209 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_154 P u) ec91734_2642_1_64) (Nat.add ec91734_2642_1_268 ec91734_2642_1_209) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_435 P u (ec91734_2642_1_154 P u) ec91734_2642_1_64 ec91734_2642_1_268 ec91734_2642_1_209 (ec91734_2642_1_471 P u)

omit h in
theorem ec91734_2642_1_480 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec91734_2642_1_24) (Nat.mul (nat_lit 4) ec91734_2642_1_266) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_437 P u ec91734_2642_1_24 ec91734_2642_1_266 (nat_lit 4) (ec91734_2642_1_475 P u)

omit h in
theorem ec91734_2642_1_483 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2642_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_174) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_174 ec91734_2642_1_28 (ec91734_2642_1_405 P u) (ec91734_2642_1_477 P u)

omit h in
theorem ec91734_2642_1_486 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec91734_2642_1_24) ec91734_2642_1_270 → @Eq.{1} Real ec91734_2642_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec91734_2642_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_264 ec91734_2642_1_270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_438 P u ec91734_2642_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec91734_2642_1_24) ec91734_2642_1_264 ec91734_2642_1_270 (ec91734_2642_1_483 P u)

omit h in
theorem ec91734_2642_1_493 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_122 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_167) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_167 (ec91734_2642_1_122 P) (ec91734_2642_1_400 P u) (ec91734_2642_1_488 P u)

omit h in
theorem ec91734_2642_1_497 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_122 P))) ec91734_2642_1_260 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_434 P u (ec91734_2642_1_122 P) ec91734_2642_1_260 (ec91734_2642_1_493 P u)

omit h in
theorem ec91734_2642_1_500 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_13 u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_163 (ec91734_2642_1_13 u) (ec91734_2642_1_398 P u) (ec91734_2642_1_492 P u)

omit h in
theorem ec91734_2642_1_501 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_13 u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_163) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_163 (ec91734_2642_1_13 u) (ec91734_2642_1_398 P u) (ec91734_2642_1_492 P u)

omit h in
theorem ec91734_2642_1_503 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_138 P) ec91734_2642_1_253 → @Eq.{1} Real (ec91734_2642_1_138 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_122 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_260 ec91734_2642_1_253) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_122 P)) (ec91734_2642_1_138 P) ec91734_2642_1_260 ec91734_2642_1_253 (ec91734_2642_1_497 P u)

omit h in
theorem ec91734_2642_1_505 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_32 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_159) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_159 (ec91734_2642_1_32 P) (ec91734_2642_1_397 P u) (ec91734_2642_1_502 P u)

omit h in
theorem ec91734_2642_1_509 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_59 P) ec91734_2642_1_255 → @Eq.{1} Real (ec91734_2642_1_59 P) (ec91734_2642_1_32 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_257 ec91734_2642_1_255) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u (ec91734_2642_1_32 P) (ec91734_2642_1_59 P) ec91734_2642_1_257 ec91734_2642_1_255 (ec91734_2642_1_505 P u)

omit h in
theorem ec91734_2642_1_512 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_59 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_153 (ec91734_2642_1_59 P) (ec91734_2642_1_395 P u) (ec91734_2642_1_506 P u)

omit h in
theorem ec91734_2642_1_514 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_59 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_153) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_153 (ec91734_2642_1_59 P) (ec91734_2642_1_395 P u) (ec91734_2642_1_506 P u)

omit h in
theorem ec91734_2642_1_516 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2642_1_31) ec91734_2642_1_283 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_59 P) ec91734_2642_1_31)) (Nat.add ec91734_2642_1_254 ec91734_2642_1_283) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_430 P u (ec91734_2642_1_59 P) ec91734_2642_1_31 ec91734_2642_1_254 ec91734_2642_1_283 (ec91734_2642_1_514 P u)

omit h in
theorem ec91734_2642_1_517 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_138 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_150 (ec91734_2642_1_138 P) (ec91734_2642_1_392 P u) (ec91734_2642_1_513 P u)

omit h in
theorem ec91734_2642_1_519 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_138 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_150) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_150 (ec91734_2642_1_138 P) (ec91734_2642_1_392 P u) (ec91734_2642_1_513 P u)

omit h in
theorem ec91734_2642_1_520 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_13 u)) ec91734_2642_1_258 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_138 P) (ec91734_2642_1_13 u))) (Nat.add ec91734_2642_1_252 ec91734_2642_1_258) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_430 P u (ec91734_2642_1_138 P) (ec91734_2642_1_13 u) ec91734_2642_1_252 ec91734_2642_1_258 (ec91734_2642_1_517 P u)

omit h in
theorem ec91734_2642_1_521 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_38 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_145) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_145 (ec91734_2642_1_38 P) (ec91734_2642_1_391 P u) (ec91734_2642_1_518 P u)

omit h in
theorem ec91734_2642_1_523 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_38 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_145) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_145 (ec91734_2642_1_38 P) (ec91734_2642_1_391 P u) (ec91734_2642_1_518 P u)

omit h in
theorem ec91734_2642_1_524 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_141 P) ec91734_2642_1_242 → @Eq.{1} Real (ec91734_2642_1_141 P) (ec91734_2642_1_38 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_251 ec91734_2642_1_242) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u (ec91734_2642_1_38 P) (ec91734_2642_1_141 P) ec91734_2642_1_251 ec91734_2642_1_242 (ec91734_2642_1_521 P u)

omit h in
theorem ec91734_2642_1_526 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_144 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_134 (ec91734_2642_1_144 P) (ec91734_2642_1_388 P u) (ec91734_2642_1_522 P u)

omit h in
theorem ec91734_2642_1_527 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_144 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_134 (ec91734_2642_1_144 P) (ec91734_2642_1_388 P u) (ec91734_2642_1_522 P u)

omit h in
theorem ec91734_2642_1_528 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_152 P) ec91734_2642_1_233 → @Eq.{1} Real (ec91734_2642_1_152 P) (ec91734_2642_1_144 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_249 ec91734_2642_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u (ec91734_2642_1_144 P) (ec91734_2642_1_152 P) ec91734_2642_1_249 ec91734_2642_1_233 (ec91734_2642_1_526 P u)

omit h in
theorem ec91734_2642_1_530 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_162 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_127) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_127 (ec91734_2642_1_162 P u) (ec91734_2642_1_386 P u) (ec91734_2642_1_525 P u)

omit h in
theorem ec91734_2642_1_533 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_165 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_119) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_119 (ec91734_2642_1_165 P u) (ec91734_2642_1_382 P) (ec91734_2642_1_531 P u)

omit h in
theorem ec91734_2642_1_537 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_162 P u) ec91734_2642_1_247 → @Eq.{1} Real (ec91734_2642_1_165 P u) (ec91734_2642_1_162 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_241 ec91734_2642_1_247) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_438 P u (ec91734_2642_1_165 P u) (ec91734_2642_1_162 P u) ec91734_2642_1_241 ec91734_2642_1_247 (ec91734_2642_1_533 P u)

omit h in
theorem ec91734_2642_1_540 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_59 P) ec91734_2642_1_31)) (Nat.add ec91734_2642_1_254 ec91734_2642_1_283) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_516 P u (ec91734_2642_1_447 P u)

omit h in
theorem ec91734_2642_1_541 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_126 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_110) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_110 (ec91734_2642_1_126 P) (ec91734_2642_1_375 P) (ec91734_2642_1_534 P u)

omit h in
theorem ec91734_2642_1_543 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_126 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_110) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_110 (ec91734_2642_1_126 P) (ec91734_2642_1_375 P) (ec91734_2642_1_534 P u)

omit h in
theorem ec91734_2642_1_545 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec91734_2642_1_126 P)) (Nat.mul (nat_lit 2) ec91734_2642_1_238) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_437 P u (ec91734_2642_1_126 P) ec91734_2642_1_238 (nat_lit 2) (ec91734_2642_1_543 P u)

omit h in
theorem ec91734_2642_1_546 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) ec91734_2642_1_64 ec91734_2642_1_209 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_131 P) ec91734_2642_1_64) (Nat.add ec91734_2642_1_239 ec91734_2642_1_209) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_435 P u (ec91734_2642_1_131 P) ec91734_2642_1_64 ec91734_2642_1_239 ec91734_2642_1_209 (ec91734_2642_1_541 P u)

omit h in
theorem ec91734_2642_1_548 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_135 P) ec91734_2642_1_236 → @Eq.{1} Real (ec91734_2642_1_135 P) (ec91734_2642_1_126 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_239 ec91734_2642_1_236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u (ec91734_2642_1_126 P) (ec91734_2642_1_135 P) ec91734_2642_1_239 ec91734_2642_1_236 (ec91734_2642_1_541 P u)

omit h in
theorem ec91734_2642_1_549 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_136 P) ec91734_2642_1_277 → @Eq.{1} Real (ec91734_2642_1_136 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_59 P) ec91734_2642_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_343 ec91734_2642_1_277) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_59 P) ec91734_2642_1_31) (ec91734_2642_1_136 P) ec91734_2642_1_343 ec91734_2642_1_277 (ec91734_2642_1_540 P u)

omit h in
theorem ec91734_2642_1_551 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_135 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_104) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_104 (ec91734_2642_1_135 P) (ec91734_2642_1_363 P) (ec91734_2642_1_542 P u)

omit h in
theorem ec91734_2642_1_556 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_26 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_99) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_99 (ec91734_2642_1_26 P) (ec91734_2642_1_359 P) (ec91734_2642_1_552 P u)

omit h in
theorem ec91734_2642_1_560 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_152 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_93 (ec91734_2642_1_152 P) (ec91734_2642_1_348 P) (ec91734_2642_1_557 P u)

omit h in
theorem ec91734_2642_1_561 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_152 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_93) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_93 (ec91734_2642_1_152 P) (ec91734_2642_1_348 P) (ec91734_2642_1_557 P u)

omit h in
theorem ec91734_2642_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2642_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec91734_2642_1_24) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_264 ec91734_2642_1_270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_486 P u (ec91734_2642_1_480 P u)

omit h in
theorem ec91734_2642_1_564 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_264 ec91734_2642_1_270) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_563 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 16) (nat_lit 4) (nat_lit 2) (@Eq.refl.{1} Bool Bool.true))

omit h in
theorem ec91734_2642_1_565 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_26 P)) ec91734_2642_1_235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_152 P) (ec91734_2642_1_26 P))) (Nat.add ec91734_2642_1_232 ec91734_2642_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_430 P u (ec91734_2642_1_152 P) (ec91734_2642_1_26 P) ec91734_2642_1_232 ec91734_2642_1_235 (ec91734_2642_1_561 P u)

omit h in
theorem ec91734_2642_1_567 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_173 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_91 (ec91734_2642_1_173 P) (ec91734_2642_1_317 P) (ec91734_2642_1_562 P u)

omit h in
theorem ec91734_2642_1_568 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_173 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_91) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_91 (ec91734_2642_1_173 P) (ec91734_2642_1_317 P) (ec91734_2642_1_562 P u)

omit h in
theorem ec91734_2642_1_569 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 1638399)) ec91734_2642_1_342) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_342 Bool.false (nat_lit 1638399) (ec91734_2642_1_564 P u)

omit h in
theorem ec91734_2642_1_571 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_132 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_88 (ec91734_2642_1_132 P) (ec91734_2642_1_293 P) (ec91734_2642_1_566 P u)

omit h in
theorem ec91734_2642_1_572 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_132 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_88) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_88 (ec91734_2642_1_132 P) (ec91734_2642_1_293 P) (ec91734_2642_1_566 P u)

omit h in
theorem ec91734_2642_1_573 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_13 u) ec91734_2642_1_259 → @LE.le.{0} Real Real.instLE (ec91734_2642_1_173 P) (ec91734_2642_1_13 u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_231 ec91734_2642_1_259) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_429 P u (ec91734_2642_1_173 P) (ec91734_2642_1_13 u) ec91734_2642_1_231 ec91734_2642_1_259 (ec91734_2642_1_568 P u)

omit h in
theorem ec91734_2642_1_575 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_324 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_345 ec91734_2642_1_324) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_345 ec91734_2642_1_324 Bool.false Bool.false (ec91734_2642_1_569 P u)

omit h in
theorem ec91734_2642_1_576 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_146 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_82) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_82 (ec91734_2642_1_146 P) (ec91734_2642_1_245 P) (ec91734_2642_1_570 P u)

omit h in
theorem ec91734_2642_1_579 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_146 P) ec91734_2642_1_225 → @Eq.{1} Real (ec91734_2642_1_146 P) (ec91734_2642_1_132 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_228 ec91734_2642_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u (ec91734_2642_1_132 P) (ec91734_2642_1_146 P) ec91734_2642_1_228 ec91734_2642_1_225 (ec91734_2642_1_572 P u)

omit h in
theorem ec91734_2642_1_582 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_39 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_66) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_66 (ec91734_2642_1_39 P) (ec91734_2642_1_226 P) (ec91734_2642_1_578 P u)

omit h in
theorem ec91734_2642_1_584 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (ec91734_2642_1_106 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_62) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_62 (ec91734_2642_1_106 P) (ec91734_2642_1_178 P) (ec91734_2642_1_580 P u)

omit h in
theorem ec91734_2642_1_587 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2642_1_39 P))) (Nat.mul (nat_lit 300) ec91734_2642_1_221) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_428 P u (ec91734_2642_1_39 P) ec91734_2642_1_221 (nat_lit 300) (ec91734_2642_1_582 P u)

omit h in
theorem ec91734_2642_1_589 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_36) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_36 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2642_1_160 (ec91734_2642_1_586 P u)

omit h in
theorem ec91734_2642_1_590 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 ec91734_2642_1_36) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u ec91734_2642_1_36 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2642_1_160 (ec91734_2642_1_586 P u)

omit h in
theorem ec91734_2642_1_591 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_106 P) ec91734_2642_1_217 → @Eq.{1} Real (ec91734_2642_1_106 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2642_1_39 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_224 ec91734_2642_1_217) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2642_1_39 P)) (ec91734_2642_1_106 P) ec91734_2642_1_224 ec91734_2642_1_217 (ec91734_2642_1_587 P u)

omit h in
theorem ec91734_2642_1_593 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) ec91734_2642_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 ec91734_2642_1_10) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u ec91734_2642_1_10 ec91734_2642_1_105 ec91734_2642_1_80 (ec91734_2642_1_588 P u)

omit h in
theorem ec91734_2642_1_595 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u) ec91734_2642_1_10 ec91734_2642_1_80 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_426 P u ec91734_2642_1_10 ec91734_2642_1_105 ec91734_2642_1_80 (ec91734_2642_1_588 P u)

omit h in
theorem ec91734_2642_1_596 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) ec91734_2642_1_214 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_434 P u (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2642_1_214 (ec91734_2642_1_589 P u)

omit h in
theorem ec91734_2642_1_597 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))) (Nat.mul (nat_lit 10000) ec91734_2642_1_212) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_428 P u (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2642_1_212 (nat_lit 10000) (ec91734_2642_1_590 P u)

omit h in
theorem ec91734_2642_1_598 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 387) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (Nat.mul (nat_lit 387) ec91734_2642_1_214) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_437 P u (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) ec91734_2642_1_214 (nat_lit 387) (ec91734_2642_1_589 P u)

omit h in
theorem ec91734_2642_1_599 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_136 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_59 P) ec91734_2642_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_343 ec91734_2642_1_277) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_549 P u (ec91734_2642_1_455 P u)

omit h in
theorem ec91734_2642_1_600 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2642_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2642_1_201 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_423 P u (nat_lit 1) ec91734_2642_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 125544620754803303824)) (ec91734_2642_1_595 P u)

omit h in
theorem ec91734_2642_1_601 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 125544620754803303824) ec91734_2642_1_201 (ec91734_2642_1_422 P u)) ec91734_2642_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2642_1_201 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_424 P u (nat_lit 1) ec91734_2642_1_45 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 125544620754803303824)) (ec91734_2642_1_595 P u)

omit h in
theorem ec91734_2642_1_603 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2642_1_105) (Nat.mul (nat_lit 100) ec91734_2642_1_210) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_437 P u ec91734_2642_1_105 ec91734_2642_1_210 (nat_lit 100) (ec91734_2642_1_593 P u)

omit h in
theorem ec91734_2642_1_604 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_29 P))) ec91734_2642_1_220 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_434 P u (ec91734_2642_1_29 P) ec91734_2642_1_220 (ec91734_2642_1_598 P u)

omit h in
theorem ec91734_2642_1_605 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) ec91734_2642_1_24 ec91734_2642_1_266 → @Eq.{1} Real ec91734_2642_1_24 ec91734_2642_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_207 ec91734_2642_1_266) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u ec91734_2642_1_105 ec91734_2642_1_24 ec91734_2642_1_207 ec91734_2642_1_266 (ec91734_2642_1_594 P u)

omit h in
theorem ec91734_2642_1_606 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_38 P) ec91734_2642_1_250 → @Eq.{1} Real (ec91734_2642_1_38 P) (ec91734_2642_1_17 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_214 ec91734_2642_1_250) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u (ec91734_2642_1_17 P) (ec91734_2642_1_38 P) ec91734_2642_1_214 ec91734_2642_1_250 (ec91734_2642_1_596 P u)

omit h in
theorem ec91734_2642_1_607 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_132 P) ec91734_2642_1_229 → @Eq.{1} Real (ec91734_2642_1_132 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_219 ec91734_2642_1_229) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) (ec91734_2642_1_132 P) ec91734_2642_1_219 ec91734_2642_1_229 (ec91734_2642_1_597 P u)

omit h in
theorem ec91734_2642_1_609 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec91734_2642_1_45) (Nat.mul (nat_lit 1048576) ec91734_2642_1_205) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_437 P u ec91734_2642_1_45 ec91734_2642_1_205 (nat_lit 1048576) (ec91734_2642_1_601 P u)

omit h in
theorem ec91734_2642_1_610 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2642_1_45)) (Nat.mul (nat_lit 69) ec91734_2642_1_204) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_428 P u ec91734_2642_1_45 ec91734_2642_1_204 (nat_lit 69) (ec91734_2642_1_600 P u)

omit h in
theorem ec91734_2642_1_611 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_144 P) ec91734_2642_1_248 → @Eq.{1} Real (ec91734_2642_1_144 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_29 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_220 ec91734_2642_1_248) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_29 P)) (ec91734_2642_1_144 P) ec91734_2642_1_220 ec91734_2642_1_248 (ec91734_2642_1_604 P u)

omit h in
theorem ec91734_2642_1_614 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2642_1_45 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add (nat_lit 0) ec91734_2642_1_205) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_436 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2642_1_45 (nat_lit 0) ec91734_2642_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2642_1_425 P u)) (ec91734_2642_1_601 P u)

omit h in
theorem ec91734_2642_1_615 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add (nat_lit 0) ec91734_2642_1_205) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_614 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h in
theorem ec91734_2642_1_616 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2642_1_105) ec91734_2642_1_213 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2642_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2642_1_105) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_208 ec91734_2642_1_213) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_436 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2642_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2642_1_105) ec91734_2642_1_208 ec91734_2642_1_213 (ec91734_2642_1_610 P u)

omit h in
theorem ec91734_2642_1_619 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 8478677493744461055)) ec91734_2642_1_206) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_206 Bool.true (nat_lit 8478677493744461055) (ec91734_2642_1_615 P u)

omit h in
theorem ec91734_2642_1_625 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_138 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_122 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_260 ec91734_2642_1_253) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_503 P u (ec91734_2642_1_519 P u)

omit h in
theorem ec91734_2642_1_626 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_260 ec91734_2642_1_253) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_625 P u (ec91734_2642_1_121 P).1

omit h in
theorem ec91734_2642_1_627 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_138 P) (ec91734_2642_1_13 u))) (Nat.add ec91734_2642_1_252 ec91734_2642_1_258) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_520 P u (ec91734_2642_1_500 P u)

omit h in
theorem ec91734_2642_1_628 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_59 P) (ec91734_2642_1_32 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_257 ec91734_2642_1_255) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_509 P u (ec91734_2642_1_512 P u)

omit h in
theorem ec91734_2642_1_629 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_257 ec91734_2642_1_255) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_628 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))

omit h in
theorem ec91734_2642_1_631 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 1638399)) ec91734_2642_1_336) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_336 Bool.false (nat_lit 1638399) (ec91734_2642_1_626 P u)

omit h in
theorem ec91734_2642_1_632 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 2064376029183999)) ec91734_2642_1_333) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_333 Bool.false (nat_lit 2064376029183999) (ec91734_2642_1_629 P u)

omit h in
theorem ec91734_2642_1_633 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_157 P u) ec91734_2642_1_272 → @Eq.{1} Real (ec91734_2642_1_157 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_138 P) (ec91734_2642_1_13 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_332 ec91734_2642_1_272) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_138 P) (ec91734_2642_1_13 u)) (ec91734_2642_1_157 P u) ec91734_2642_1_332 ec91734_2642_1_272 (ec91734_2642_1_627 P u)

omit h in
theorem ec91734_2642_1_634 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_339 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_337 ec91734_2642_1_339) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_337 ec91734_2642_1_339 Bool.false Bool.false (ec91734_2642_1_632 P u)

omit h in
theorem ec91734_2642_1_636 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2642_1_173 P) (ec91734_2642_1_13 u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_231 ec91734_2642_1_259) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_573 P u (ec91734_2642_1_501 P u)

omit h in
theorem ec91734_2642_1_638 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real ec91734_2642_1_24 ec91734_2642_1_105 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_207 ec91734_2642_1_266) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_605 P u (ec91734_2642_1_475 P u)

omit h in
theorem ec91734_2642_1_639 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_207 ec91734_2642_1_266) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_638 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

omit h in
theorem ec91734_2642_1_641 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_154 P u) ec91734_2642_1_64) (Nat.add ec91734_2642_1_268 ec91734_2642_1_209) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_474 P u (ec91734_2642_1_609 P u)

omit h in
theorem ec91734_2642_1_646 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 3713812476485631999)) ec91734_2642_1_320) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_320 Bool.false (nat_lit 3713812476485631999) (ec91734_2642_1_639 P u)

omit h in
theorem ec91734_2642_1_649 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_141 P) (ec91734_2642_1_38 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_251 ec91734_2642_1_242) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_524 P u (ec91734_2642_1_545 P u)

omit h in
theorem ec91734_2642_1_650 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_251 ec91734_2642_1_242) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_649 P u (ec91734_2642_1_227 P)

omit h in
theorem ec91734_2642_1_652 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_165 P u) (ec91734_2642_1_162 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_241 ec91734_2642_1_247) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_537 P u (ec91734_2642_1_530 P u)

omit h in
theorem ec91734_2642_1_653 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_241 ec91734_2642_1_247) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_652 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2642_1_158 P u)).2

omit h in
theorem ec91734_2642_1_655 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 15749939199)) ec91734_2642_1_328) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_328 Bool.false (nat_lit 15749939199) (ec91734_2642_1_650 P u)

omit h in
theorem ec91734_2642_1_658 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 24)) ec91734_2642_1_321) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_321 Bool.false (nat_lit 24) (ec91734_2642_1_653 P u)

omit h in
theorem ec91734_2642_1_659 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_157 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_138 P) (ec91734_2642_1_13 u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_332 ec91734_2642_1_272) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_633 P u (ec91734_2642_1_467 P u)

omit h in
theorem ec91734_2642_1_660 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_327 ec91734_2642_1_300) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_327 ec91734_2642_1_300 Bool.false Bool.false (ec91734_2642_1_658 P u)

omit h in
theorem ec91734_2642_1_663 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_152 P) (ec91734_2642_1_144 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_249 ec91734_2642_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_528 P u (ec91734_2642_1_560 P u)

omit h in
theorem ec91734_2642_1_664 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_249 ec91734_2642_1_233) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_663 P u (ec91734_2642_1_149 P).2

omit h in
theorem ec91734_2642_1_668 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 1638399)) ec91734_2642_1_313) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_313 Bool.false (nat_lit 1638399) (ec91734_2642_1_664 P u)

omit h in
theorem ec91734_2642_1_669 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_135 P) (ec91734_2642_1_126 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_239 ec91734_2642_1_236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_548 P u (ec91734_2642_1_551 P u)

omit h in
theorem ec91734_2642_1_670 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_239 ec91734_2642_1_236) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_669 P u (ec91734_2642_1_128 P).2

omit h in
theorem ec91734_2642_1_672 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_330 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_319 ec91734_2642_1_330) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_319 ec91734_2642_1_330 Bool.false Bool.false (ec91734_2642_1_668 P u)

omit h in
theorem ec91734_2642_1_673 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 24)) ec91734_2642_1_311) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_311 Bool.false (nat_lit 24) (ec91734_2642_1_670 P u)

omit h in
theorem ec91734_2642_1_675 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_38 P) (ec91734_2642_1_17 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_214 ec91734_2642_1_250) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_606 P u (ec91734_2642_1_523 P u)

omit h in
theorem ec91734_2642_1_676 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_214 ec91734_2642_1_250) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_675 P u (ec91734_2642_1_14 P)

omit h in
theorem ec91734_2642_1_677 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_152 P) (ec91734_2642_1_26 P))) (Nat.add ec91734_2642_1_232 ec91734_2642_1_235) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_565 P u (ec91734_2642_1_556 P u)

omit h in
theorem ec91734_2642_1_679 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 15749939199)) ec91734_2642_1_307) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_307 Bool.false (nat_lit 15749939199) (ec91734_2642_1_676 P u)

omit h in
theorem ec91734_2642_1_680 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (ec91734_2642_1_173 P) ec91734_2642_1_230 → @Eq.{1} Real (ec91734_2642_1_173 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_152 P) (ec91734_2642_1_26 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_306 ec91734_2642_1_230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_433 P u (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_152 P) (ec91734_2642_1_26 P)) (ec91734_2642_1_173 P) ec91734_2642_1_306 ec91734_2642_1_230 (ec91734_2642_1_677 P u)

omit h in
theorem ec91734_2642_1_681 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_144 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2642_1_29 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_220 ec91734_2642_1_248) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_611 P u (ec91734_2642_1_527 P u)

omit h in
theorem ec91734_2642_1_682 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_220 ec91734_2642_1_248) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_681 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2642_1_144 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 387) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91734_2642_1_107 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.true (nat_lit 387) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec91734_2642_1_97 Bool.false (nat_lit 387) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 387)))))

omit h in
theorem ec91734_2642_1_685 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 1638399)) ec91734_2642_1_308) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_308 Bool.false (nat_lit 1638399) (ec91734_2642_1_682 P u)

omit h in
theorem ec91734_2642_1_687 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_309 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_310 ec91734_2642_1_309) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_310 ec91734_2642_1_309 Bool.false Bool.false (ec91734_2642_1_685 P u)

omit h in
theorem ec91734_2642_1_688 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2642_1_157 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_154 P u) ec91734_2642_1_64) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_274 ec91734_2642_1_322) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_473 P u (ec91734_2642_1_641 P u)

omit h in
theorem ec91734_2642_1_690 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_146 P) (ec91734_2642_1_132 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_228 ec91734_2642_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_579 P u (ec91734_2642_1_576 P u)

omit h in
theorem ec91734_2642_1_691 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_228 ec91734_2642_1_225) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_690 P u (ec91734_2642_1_139 P).2

omit h in
theorem ec91734_2642_1_692 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2642_1_425 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_131 P) ec91734_2642_1_64) (Nat.add ec91734_2642_1_239 ec91734_2642_1_209) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_546 P u (ec91734_2642_1_609 P u)

omit h in
theorem ec91734_2642_1_694 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 1638399)) ec91734_2642_1_301) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_301 Bool.false (nat_lit 1638399) (ec91734_2642_1_691 P u)

omit h in
theorem ec91734_2642_1_696 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_316 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_303 ec91734_2642_1_316) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_303 ec91734_2642_1_316 Bool.false Bool.false (ec91734_2642_1_694 P u)

omit h in
theorem ec91734_2642_1_697 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_132 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_219 ec91734_2642_1_229) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_607 P u (ec91734_2642_1_571 P u)

omit h in
theorem ec91734_2642_1_698 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_219 ec91734_2642_1_229) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_697 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec91734_2642_1_132 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec91734_2642_1_102 (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) Bool.false (nat_lit 10000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10000))))

omit h in
theorem ec91734_2642_1_699 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_106 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2642_1_39 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_224 ec91734_2642_1_217) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_591 P u (ec91734_2642_1_584 P u)

omit h in
theorem ec91734_2642_1_700 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_224 ec91734_2642_1_217) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_699 P u (ec91734_2642_1_89 P).2.1

omit h in
theorem ec91734_2642_1_701 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 1638399)) ec91734_2642_1_298) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_298 Bool.false (nat_lit 1638399) (ec91734_2642_1_698 P u)

omit h in
theorem ec91734_2642_1_702 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 2064376029183999)) ec91734_2642_1_297) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_297 Bool.false (nat_lit 2064376029183999) (ec91734_2642_1_700 P u)

omit h in
theorem ec91734_2642_1_703 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec91734_2642_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2642_1_105) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_208 ec91734_2642_1_213) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_616 P u (ec91734_2642_1_603 P u)

omit h in
theorem ec91734_2642_1_704 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_208 ec91734_2642_1_213) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_703 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit h in
theorem ec91734_2642_1_705 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2642_1_136 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_131 P) ec91734_2642_1_64) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_279 ec91734_2642_1_302) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_464 P u (ec91734_2642_1_692 P u)

omit h in
theorem ec91734_2642_1_706 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.mul (Nat.succ (nat_lit 123358079858516223)) ec91734_2642_1_295) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_431 P u ec91734_2642_1_295 Bool.true (nat_lit 123358079858516223) (ec91734_2642_1_704 P u)

omit h in
theorem ec91734_2642_1_708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_299 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_296 ec91734_2642_1_299) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_296 ec91734_2642_1_299 Bool.true Bool.false (ec91734_2642_1_706 P u)

omit h in
theorem ec91734_2642_1_711 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_345 ec91734_2642_1_324) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_575 P u (ec91734_2642_1_646 P u)

omit h in
theorem ec91734_2642_1_712 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_337 ec91734_2642_1_339) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_634 P u (ec91734_2642_1_631 P u)

omit h in
theorem ec91734_2642_1_713 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_380 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_381 ec91734_2642_1_380) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_381 ec91734_2642_1_380 Bool.false Bool.false (ec91734_2642_1_712 P u)

omit h in
theorem ec91734_2642_1_714 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2642_1_173 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2642_1_152 P) (ec91734_2642_1_26 P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_306 ec91734_2642_1_230) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_680 P u (ec91734_2642_1_567 P u)

omit h in
theorem ec91734_2642_1_721 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_319 ec91734_2642_1_330) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_672 P u (ec91734_2642_1_655 P u)

omit h in
theorem ec91734_2642_1_722 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_369 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_377 ec91734_2642_1_369) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_377 ec91734_2642_1_369 Bool.false Bool.false (ec91734_2642_1_721 P u)

omit h in
theorem ec91734_2642_1_725 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_327 ec91734_2642_1_300) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_660 P u (ec91734_2642_1_701 P u)

omit h in
theorem ec91734_2642_1_726 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_303 ec91734_2642_1_316) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_696 P u (ec91734_2642_1_673 P u)

omit h in
theorem ec91734_2642_1_727 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_310 ec91734_2642_1_309) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_687 P u (ec91734_2642_1_679 P u)

omit h in
theorem ec91734_2642_1_728 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_370 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_368 ec91734_2642_1_370) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_368 ec91734_2642_1_370 Bool.false Bool.false (ec91734_2642_1_726 P u)

omit h in
theorem ec91734_2642_1_733 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_296 ec91734_2642_1_299) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_708 P u (ec91734_2642_1_702 P u)

omit h in
theorem ec91734_2642_1_734 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_381 ec91734_2642_1_380) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_713 P u (ec91734_2642_1_711 P u)

omit h in
theorem ec91734_2642_1_736 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_377 ec91734_2642_1_369) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_722 P u (ec91734_2642_1_727 P u)

omit h in
theorem ec91734_2642_1_737 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) ec91734_2642_1_399 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_396 ec91734_2642_1_399) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u ec91734_2642_1_396 ec91734_2642_1_399 Bool.false Bool.false (ec91734_2642_1_736 P u)

omit h in
theorem ec91734_2642_1_738 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_368 ec91734_2642_1_370) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_728 P u (ec91734_2642_1_725 P u)

omit h in
theorem ec91734_2642_1_744 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add ec91734_2642_1_396 ec91734_2642_1_399) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_737 P u (ec91734_2642_1_734 P u)

omit h in
theorem ec91734_2642_1_750 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2642_1_425 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2642_1_432 P u

omit h in
@[reducible] noncomputable def ec91734_2864_1_306 :
    Nat :=
  ec91734_2864_1_136 ec91734_2864_1_52

omit h in
@[reducible] noncomputable def ec91734_2864_1_532 :
    Nat :=
  ec91734_2864_1_352 ec91734_2864_1_13

omit h in
theorem ec91734_2864_1_557 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2864_1_1 P u) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2864_1_1 P u) ec91734_2864_1_76)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2864_1_1 P u) ec91734_2864_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec91734_2864_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2864_1_1 P u)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec91734_2864_1_1 P u) → @LE.le.{0} Real Real.instLE (ec91734_2864_1_1 P u) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2864_1_1 P u) ec91734_2864_1_76) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ (ec91734_2864_1_108 P u ec91734_2864_1_76 (@Eq.refl.{1} Bool Bool.true)).2

omit h in
theorem ec91734_2864_1_563 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2864_1_1 P u) ec91734_2864_1_76)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec91734_2864_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec91734_2864_1_1 P u))) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ (ec91734_2864_1_557 P u).2.1

omit h in
theorem ec91734_2864_1_807 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.exp (ec91734_2864_1_769 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2864_1_804 P).1

omit h in
theorem ec91734_2864_1_921 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec91734_2864_1_900 P))) (ec91734_2864_1_900 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2864_1_914 P).2

omit h in
theorem ec91734_2864_1_1708 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (ec91734_2864_1_814 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_119 (ec91734_2864_1_881 P) ec91734_2864_1_175 (ec91734_2864_1_814 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_101 (nat_lit 0) (ec91734_2864_1_126 (ec91734_2864_1_881 P) (nat_lit 1) (ec91734_2864_1_789 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec91734_2864_1_972 P)) (ec91734_2864_1_983 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_956 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_789 P) (nat_lit 0) ec91734_2864_1_111 (ec91734_2864_1_983 P) (ec91734_2864_1_98 (ec91734_2864_1_881 P) (nat_lit 1) (ec91734_2864_1_789 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec91734_2864_1_972 P)) (ec91734_2864_1_807 P))

omit h in
theorem ec91734_2864_1_1779 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) ec91734_2864_1_667 ec91734_2864_1_966 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec91734_2864_1_667) (Nat.mul n ec91734_2864_1_966) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1771 P u ec91734_2864_1_667 ec91734_2864_1_966

omit h in
theorem ec91734_2864_1_1783 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec91734_2864_1_276 (ec91734_2864_1_1649 P u)) (ec91734_2864_1_1504 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_276 ec91734_2864_1_205) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1651 P u ec91734_2864_1_205 (ec91734_2864_1_1504 P u) (ec91734_2864_1_1535 P u) (ec91734_2864_1_1654 P u)

omit h in
theorem ec91734_2864_1_1796 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec91734_2864_1_12 P) ec91734_2864_1_78) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ (ec91734_2864_1_559 P).1 (ec91734_2864_1_1795 P)

omit h in
theorem ec91734_2864_1_1811 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_707 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_823 ec91734_2864_1_779) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1764 P u ec91734_2864_1_779 (ec91734_2864_1_707 P) (ec91734_2864_1_1758 P u) (ec91734_2864_1_1765 P u)

omit h in
theorem ec91734_2864_1_1828 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1180591620717411303580) ec91734_2864_1_678 (ec91734_2864_1_1691 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_916 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_678 ec91734_2864_1_546) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1697 P u ec91734_2864_1_546 (ec91734_2864_1_916 P) (ec91734_2864_1_1612 P u) (ec91734_2864_1_1816 P u)

omit h in
theorem ec91734_2864_1_1839 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2958924) ec91734_2864_1_704 (ec91734_2864_1_1616 P) ec91734_2864_1_9 ec91734_2864_1_410 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1625 P ec91734_2864_1_9 ec91734_2864_1_73 ec91734_2864_1_410 (ec91734_2864_1_1837 P)

omit h in
theorem ec91734_2864_1_1847 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1134 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_333 (ec91734_2864_1_1468 P u) (ec91734_2864_1_560 ec91734_2864_1_1115) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1134 P u) (nat_lit 0) ec91734_2864_1_334 (ec91734_2864_1_1481 P u) (ec91734_2864_1_1759 P u) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_1480 P u ec91734_2864_1_551 ec91734_2864_1_1115 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1475 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_789 P) (nat_lit 0) ec91734_2864_1_401 (ec91734_2864_1_1482 P u) (ec91734_2864_1_1731 P u) (ec91734_2864_1_807 P)) (ec91734_2864_1_1480 P u ec91734_2864_1_580 ec91734_2864_1_932 Bool.false Bool.false (ec91734_2864_1_1483 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_656 P u) (nat_lit 0) ec91734_2864_1_500 (ec91734_2864_1_1482 P u) (ec91734_2864_1_1678 P u) (ec91734_2864_1_72 P u ec91734_2864_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1) (ec91734_2864_1_1807 P u)))

omit h in
theorem ec91734_2864_1_1862 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_1467 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_823 ec91734_2864_1_633) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1764 P u ec91734_2864_1_633 (ec91734_2864_1_1467 P u) (ec91734_2864_1_1689 P u) (ec91734_2864_1_1857 P u)

omit h in
theorem ec91734_2864_1_1864 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (ec91734_2864_1_1467 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_823 ec91734_2864_1_633) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1763 P u ec91734_2864_1_633 (ec91734_2864_1_1467 P u) (ec91734_2864_1_1689 P u) (ec91734_2864_1_1857 P u)

omit h in
theorem ec91734_2864_1_1865 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) ec91734_2864_1_1503 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_1289 ec91734_2864_1_1503) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1700 P u ec91734_2864_1_1289 ec91734_2864_1_1503 Bool.false Bool.false (ec91734_2864_1_1704 P u ec91734_2864_1_1278 Bool.false (nat_lit 3) (ec91734_2864_1_1702 P u (ec91734_2864_1_916 P) (ec91734_2864_1_945 P) ec91734_2864_1_942 ec91734_2864_1_887 (ec91734_2864_1_1828 P u) (ec91734_2864_1_1699 P u ec91734_2864_1_414 (ec91734_2864_1_945 P) (ec91734_2864_1_1569 P u) (ec91734_2864_1_1827 P u)) (ec91734_2864_1_921 P)))

omit h in
theorem ec91734_2864_1_1866 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_220 ec91734_2864_1_708 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) (Nat.add ec91734_2864_1_777 ec91734_2864_1_903) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1631 P ec91734_2864_1_220 ec91734_2864_1_708 ec91734_2864_1_777 ec91734_2864_1_903 (ec91734_2864_1_1629 P ec91734_2864_1_134 ec91734_2864_1_739 (nat_lit 69) (ec91734_2864_1_1624 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2958924)) (ec91734_2864_1_1839 P))) (ec91734_2864_1_1634 P ec91734_2864_1_667 ec91734_2864_1_873 (nat_lit 100) (ec91734_2864_1_1623 P ec91734_2864_1_161 ec91734_2864_1_667 (ec91734_2864_1_1114 P) (ec91734_2864_1_1824 P)))

omit h in
theorem ec91734_2864_1_1867 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) (Nat.add ec91734_2864_1_777 ec91734_2864_1_903) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1866 P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1

omit h in
theorem ec91734_2864_1_1872 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_830 ec91734_2864_1_700) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1870 P u (ec91734_2864_1_564 P u)

omit h in
theorem ec91734_2864_1_1876 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) (Nat.mul (Nat.succ (nat_lit 2906)) ec91734_2864_1_1235) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1632 P ec91734_2864_1_1235 Bool.true (nat_lit 2906) (ec91734_2864_1_1867 P)

omit h in
theorem ec91734_2864_1_1883 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.mul (Nat.succ (nat_lit 49)) ec91734_2864_1_1129) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1670 P u ec91734_2864_1_1129 Bool.false (nat_lit 49) (ec91734_2864_1_1872 P u)

omit h in
theorem ec91734_2864_1_1884 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1294 ec91734_2864_1_1365) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1672 P u ec91734_2864_1_1294 ec91734_2864_1_1365 Bool.false Bool.false (ec91734_2864_1_1670 P u ec91734_2864_1_1277 Bool.false (nat_lit 99) (ec91734_2864_1_1669 P u (ec91734_2864_1_916 P) (ec91734_2864_1_945 P) ec91734_2864_1_934 ec91734_2864_1_896 (ec91734_2864_1_1814 P u) (ec91734_2864_1_1661 P u ec91734_2864_1_378 (ec91734_2864_1_945 P) (ec91734_2864_1_1408 P u) (ec91734_2864_1_1813 P u)) (ec91734_2864_1_921 P))) (ec91734_2864_1_1670 P u ec91734_2864_1_1355 Bool.false (nat_lit 49) (ec91734_2864_1_1666 P u (ec91734_2864_1_837 P) (ec91734_2864_1_798 P) ec91734_2864_1_997 ec91734_2864_1_1017 (ec91734_2864_1_1662 P u ec91734_2864_1_619 (ec91734_2864_1_837 P) (ec91734_2864_1_1568 P u) (ec91734_2864_1_1782 P u)) (ec91734_2864_1_1661 P u ec91734_2864_1_651 (ec91734_2864_1_798 P) (ec91734_2864_1_1610 P u) (ec91734_2864_1_1664 P u)) (ec91734_2864_1_808 P)))

omit h in
theorem ec91734_2864_1_1887 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) ec91734_2864_1_1427 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) (Nat.add ec91734_2864_1_1249 ec91734_2864_1_1427) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1633 P ec91734_2864_1_1249 ec91734_2864_1_1427 Bool.true Bool.true (ec91734_2864_1_1876 P)

omit h in
theorem ec91734_2864_1_1889 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1113 ec91734_2864_1_962) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1888 P u (ec91734_2864_1_1337 P)

omit h in
theorem ec91734_2864_1_1890 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) ec91734_2864_1_1292 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1150 ec91734_2864_1_1292) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1672 P u ec91734_2864_1_1150 ec91734_2864_1_1292 Bool.false Bool.false (ec91734_2864_1_1883 P u)

omit h in
theorem ec91734_2864_1_1892 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_692 P u) ec91734_2864_1_712) ec91734_2864_1_1375 → @LE.le.{0} Real Real.instLE (ec91734_2864_1_1467 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_692 P u) ec91734_2864_1_712) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1075 ec91734_2864_1_1375) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1769 P u (ec91734_2864_1_1467 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_692 P u) ec91734_2864_1_712) ec91734_2864_1_1075 ec91734_2864_1_1375 (ec91734_2864_1_1862 P u)

omit h in
theorem ec91734_2864_1_1896 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2864_1_945 P) (ec91734_2864_1_102 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_888 ec91734_2864_1_775) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1701 P u (ec91734_2864_1_945 P) (ec91734_2864_1_102 P u) ec91734_2864_1_888 ec91734_2864_1_775 (ec91734_2864_1_1697 P u ec91734_2864_1_414 (ec91734_2864_1_945 P) (ec91734_2864_1_1569 P u) (ec91734_2864_1_1827 P u)) (ec91734_2864_1_1699 P u ec91734_2864_1_93 (ec91734_2864_1_102 P u) (ec91734_2864_1_979 P u) (ec91734_2864_1_1849 P u))

omit h in
theorem ec91734_2864_1_1897 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_217 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_823 ec91734_2864_1_574) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1764 P u ec91734_2864_1_574 (ec91734_2864_1_217 P) (ec91734_2864_1_1686 P u) (ec91734_2864_1_1863 P u)

omit h in
theorem ec91734_2864_1_1899 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (ec91734_2864_1_217 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_823 ec91734_2864_1_574) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1763 P u ec91734_2864_1_574 (ec91734_2864_1_217 P) (ec91734_2864_1_1686 P u) (ec91734_2864_1_1863 P u)

omit h in
theorem ec91734_2864_1_1903 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT ec91734_2864_1_227 (ec91734_2864_1_940 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_801 ec91734_2864_1_942) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1706 P u ec91734_2864_1_227 (ec91734_2864_1_940 P) ec91734_2864_1_801 ec91734_2864_1_942 (ec91734_2864_1_1705 P u ec91734_2864_1_134 ec91734_2864_1_765 (nat_lit 18446744073709551616) (ec91734_2864_1_1697 P u ec91734_2864_1_5 ec91734_2864_1_134 (ec91734_2864_1_800 P u) (ec91734_2864_1_1851 P u))) (ec91734_2864_1_1828 P u)

omit h in
theorem ec91734_2864_1_1904 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1549 P u) (Nat.add ec91734_2864_1_580 ec91734_2864_1_1095) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1555 P u ec91734_2864_1_580 ec91734_2864_1_1095 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1549 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1134 P u) (nat_lit 0) ec91734_2864_1_500 (ec91734_2864_1_1556 P u) (ec91734_2864_1_1728 P u) (ec91734_2864_1_1847 P u)) (ec91734_2864_1_1555 P u ec91734_2864_1_551 ec91734_2864_1_941 Bool.false Bool.false (ec91734_2864_1_1554 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_789 P) (nat_lit 0) ec91734_2864_1_401 (ec91734_2864_1_1556 P u) (ec91734_2864_1_1777 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_789 P) (ec91734_2864_1_807 P))) (ec91734_2864_1_1822 P u))

omit h in
theorem ec91734_2864_1_1906 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.mul (Nat.succ (nat_lit 49)) ec91734_2864_1_1373) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1746 P u ec91734_2864_1_1373 Bool.false (nat_lit 49) (ec91734_2864_1_1889 P u)

omit h in
theorem ec91734_2864_1_1914 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (ec91734_2864_1_748 P) ec91734_2864_1_1116 → @LE.le.{0} Real Real.instLE (ec91734_2864_1_217 P) (ec91734_2864_1_748 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1063 ec91734_2864_1_1116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1769 P u (ec91734_2864_1_217 P) (ec91734_2864_1_748 P) ec91734_2864_1_1063 ec91734_2864_1_1116 (ec91734_2864_1_1897 P u)

omit h in
theorem ec91734_2864_1_1916 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (ec91734_2864_1_1467 P u) ec91734_2864_1_1082 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_217 P) (ec91734_2864_1_1467 P u)) (Nat.add ec91734_2864_1_1060 ec91734_2864_1_1082) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1773 P u (ec91734_2864_1_217 P) (ec91734_2864_1_1467 P u) ec91734_2864_1_1060 ec91734_2864_1_1082 (ec91734_2864_1_1899 P u)

omit h in
theorem ec91734_2864_1_1922 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_1488 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_823 ec91734_2864_1_480) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1764 P u ec91734_2864_1_480 (ec91734_2864_1_1488 P u) (ec91734_2864_1_1611 P u) (ec91734_2864_1_1898 P u)

omit h in
theorem ec91734_2864_1_1924 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (ec91734_2864_1_1488 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_823 ec91734_2864_1_480) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1763 P u ec91734_2864_1_480 (ec91734_2864_1_1488 P u) (ec91734_2864_1_1611 P u) (ec91734_2864_1_1898 P u)

omit h in
theorem ec91734_2864_1_1927 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) ec91734_2864_1_1505 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1396 ec91734_2864_1_1505) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1743 P u ec91734_2864_1_1396 ec91734_2864_1_1505 Bool.false Bool.false (ec91734_2864_1_1906 P u)

omit h in
theorem ec91734_2864_1_1928 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) (Nat.add ec91734_2864_1_1333 ec91734_2864_1_1493) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1633 P ec91734_2864_1_1333 ec91734_2864_1_1493 Bool.false Bool.false (ec91734_2864_1_1632 P ec91734_2864_1_1317 Bool.false (nat_lit 14591) (ec91734_2864_1_1628 P ec91734_2864_1_70 ec91734_2864_1_792 ec91734_2864_1_1020 ec91734_2864_1_889 (ec91734_2864_1_1624 P ec91734_2864_1_617 ec91734_2864_1_70 (ec91734_2864_1_1558 P) (ec91734_2864_1_1797 P)) (ec91734_2864_1_1623 P ec91734_2864_1_326 ec91734_2864_1_792 (ec91734_2864_1_1354 P) (ec91734_2864_1_1821 P)) ec91734_2864_1_1125)) (ec91734_2864_1_1632 P ec91734_2864_1_1490 Bool.false (nat_lit 14591) (ec91734_2864_1_1628 P ec91734_2864_1_444 ec91734_2864_1_70 ec91734_2864_1_1389 ec91734_2864_1_1021 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_2864_1_1627 P) ec91734_2864_1_132 ec91734_2864_1_62 ec91734_2864_1_1065 ec91734_2864_1_1068 (ec91734_2864_1_1629 P ec91734_2864_1_71 ec91734_2864_1_1031 (nat_lit 6) (ec91734_2864_1_1624 P ec91734_2864_1_654 ec91734_2864_1_71 (ec91734_2864_1_1570 P) (ec91734_2864_1_1775 P))) (ec91734_2864_1_1624 P ec91734_2864_1_673 ec91734_2864_1_62 (ec91734_2864_1_1595 P) (ec91734_2864_1_1622 P))) (ec91734_2864_1_1623 P ec91734_2864_1_617 ec91734_2864_1_70 (ec91734_2864_1_1558 P) (ec91734_2864_1_1797 P)) ec91734_2864_1_476))

omit h in
theorem ec91734_2864_1_1930 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1034 ec91734_2864_1_991) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1929 P u (ec91734_2864_1_921 P)

omit h in
theorem ec91734_2864_1_1938 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec91734_2864_1_1134 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec91734_2864_1_1372 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_139 (ec91734_2864_1_1134 P u) (ec91734_2864_1_1372 P u) (ec91734_2864_1_1847 P u) (ec91734_2864_1_274 (ec91734_2864_1_1543 P u) (Nat.add ec91734_2864_1_941 ec91734_2864_1_533) (ec91734_2864_1_1134 P u) (ec91734_2864_1_1372 P u) ec91734_2864_1_500 ec91734_2864_1_334 (ec91734_2864_1_1728 P u) (ec91734_2864_1_1787 P u) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec91734_2864_1_1555 P u ec91734_2864_1_941 ec91734_2864_1_533 Bool.false Bool.false (ec91734_2864_1_1822 P u) (ec91734_2864_1_1554 P u (ec91734_2864_1_814 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_401 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2864_1_1549 P u) (ec91734_2864_1_789 P) ec91734_2864_1_401 (ec91734_2864_1_1777 P u)) (ec91734_2864_1_1553 P u) (ec91734_2864_1_1708 P))))

omit h in
theorem ec91734_2864_1_1939 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1372 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_333 (ec91734_2864_1_1543 P u) (ec91734_2864_1_602 ec91734_2864_1_1095) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1372 P u) (nat_lit 0) ec91734_2864_1_334 (ec91734_2864_1_1553 P u) (ec91734_2864_1_1787 P u) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_1904 P u)

omit h in
theorem ec91734_2864_1_1941 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1372 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1372 P u) (ec91734_2864_1_1939 P u)

omit h in
theorem ec91734_2864_1_1943 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.mul (Nat.succ (nat_lit 399)) ec91734_2864_1_1362) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1746 P u ec91734_2864_1_1362 Bool.false (nat_lit 399) (ec91734_2864_1_1930 P u)

omit h in
theorem ec91734_2864_1_1944 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec91734_2864_1_1372 P u))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec91734_2864_1_1430 P u))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec91734_2864_1_1372 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec91734_2864_1_1430 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_139 (ec91734_2864_1_1372 P u) (ec91734_2864_1_1430 P u) (ec91734_2864_1_1939 P u)

omit h in
theorem ec91734_2864_1_1947 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) ec91734_2864_1_701 ec91734_2864_1_993 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_1488 P u) ec91734_2864_1_701) (Nat.add ec91734_2864_1_1030 ec91734_2864_1_993) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1773 P u (ec91734_2864_1_1488 P u) ec91734_2864_1_701 ec91734_2864_1_1030 ec91734_2864_1_993 (ec91734_2864_1_1924 P u)

omit h in
theorem ec91734_2864_1_1948 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (ec91734_2864_1_1507 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_823 ec91734_2864_1_447) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1763 P u ec91734_2864_1_447 (ec91734_2864_1_1507 P u) (ec91734_2864_1_1461 P u) (ec91734_2864_1_1923 P u)

omit h in
theorem ec91734_2864_1_1949 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_1507 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_823 ec91734_2864_1_447) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1764 P u ec91734_2864_1_447 (ec91734_2864_1_1507 P u) (ec91734_2864_1_1461 P u) (ec91734_2864_1_1923 P u)

omit h in
theorem ec91734_2864_1_1952 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_217 P) (ec91734_2864_1_1467 P u)) ec91734_2864_1_1400 → @Eq.{1} Real (ec91734_2864_1_1488 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_217 P) (ec91734_2864_1_1467 P u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1032 ec91734_2864_1_1400) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1774 P u (ec91734_2864_1_1488 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_217 P) (ec91734_2864_1_1467 P u)) ec91734_2864_1_1032 ec91734_2864_1_1400 (ec91734_2864_1_1922 P u)

omit h in
theorem ec91734_2864_1_1953 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_748 P) (ec91734_2864_1_683 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1112 ec91734_2864_1_1124) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1774 P u (ec91734_2864_1_748 P) (ec91734_2864_1_683 P) ec91734_2864_1_1112 ec91734_2864_1_1124 (ec91734_2864_1_1764 P u ec91734_2864_1_677 (ec91734_2864_1_748 P) (ec91734_2864_1_1736 P u) (ec91734_2864_1_1848 P u)) (ec91734_2864_1_1763 P u ec91734_2864_1_695 (ec91734_2864_1_683 P) (ec91734_2864_1_1754 P u) (ec91734_2864_1_1834 P u))

omit h in
theorem ec91734_2864_1_1954 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1112 ec91734_2864_1_1124) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1953 P u (ec91734_2864_1_717 P)

omit h in
theorem ec91734_2864_1_1958 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_968 ec91734_2864_1_1062) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1957 P u (ec91734_2864_1_1424 P)

omit h in
theorem ec91734_2864_1_1959 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_684 P u) (ec91734_2864_1_174 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_836 ec91734_2864_1_694) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1702 P u (ec91734_2864_1_174 P u) (ec91734_2864_1_684 P u) ec91734_2864_1_836 ec91734_2864_1_694 (ec91734_2864_1_1705 P u (ec91734_2864_1_102 P u) ec91734_2864_1_774 (nat_lit 2) (ec91734_2864_1_1697 P u ec91734_2864_1_93 (ec91734_2864_1_102 P u) (ec91734_2864_1_979 P u) (ec91734_2864_1_1849 P u))) (ec91734_2864_1_1699 P u (nat_lit 1) (ec91734_2864_1_684 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1180591620717411303580)) (ec91734_2864_1_1852 P u))

omit h in
theorem ec91734_2864_1_1960 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) ec91734_2864_1_1540 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1368 ec91734_2864_1_1540) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1743 P u ec91734_2864_1_1368 ec91734_2864_1_1540 Bool.false Bool.false (ec91734_2864_1_1943 P u)

omit h in
theorem ec91734_2864_1_1961 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_836 ec91734_2864_1_694) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1959 P u (ec91734_2864_1_564 P u)

omit h in
theorem ec91734_2864_1_1965 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_662 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_823 ec91734_2864_1_344) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1764 P u ec91734_2864_1_344 (ec91734_2864_1_662 P) (ec91734_2864_1_1348 P u) (ec91734_2864_1_1950 P u)

omit h in
theorem ec91734_2864_1_1972 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2864_1_1441) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1768 P u ec91734_2864_1_1441 Bool.false (nat_lit 99) (ec91734_2864_1_1954 P u)

omit h in
theorem ec91734_2864_1_1974 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.mul (Nat.succ (nat_lit 1)) ec91734_2864_1_1130) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1704 P u ec91734_2864_1_1130 Bool.false (nat_lit 1) (ec91734_2864_1_1961 P u)

omit h in
theorem ec91734_2864_1_1975 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_1488 P u) ec91734_2864_1_701) ec91734_2864_1_1360 → @LE.le.{0} Real Real.instLE (ec91734_2864_1_1507 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_1488 P u) ec91734_2864_1_701) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1022 ec91734_2864_1_1360) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1769 P u (ec91734_2864_1_1507 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_1488 P u) ec91734_2864_1_701) ec91734_2864_1_1022 ec91734_2864_1_1360 (ec91734_2864_1_1949 P u)

omit h in
theorem ec91734_2864_1_1977 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.mul (Nat.succ (nat_lit 49)) ec91734_2864_1_1361) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1746 P u ec91734_2864_1_1361 Bool.false (nat_lit 49) (ec91734_2864_1_1958 P u)

omit h in
theorem ec91734_2864_1_1979 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) (Nat.add ec91734_2864_1_857 ec91734_2864_1_1285) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1633 P ec91734_2864_1_857 ec91734_2864_1_1285 Bool.true Bool.false (ec91734_2864_1_1632 P ec91734_2864_1_802 Bool.true (nat_lit 200582) (ec91734_2864_1_1631 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_134 (nat_lit 0) ec91734_2864_1_767 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1627 P)) (ec91734_2864_1_1623 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2958924)) (ec91734_2864_1_1839 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec91734_2864_1_1632 P ec91734_2864_1_1270 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2864_1_1627 P) (ec91734_2864_1_730 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec91734_2864_1_165 P)) ec91734_2864_1_832 ec91734_2864_1_958 (ec91734_2864_1_1624 P ec91734_2864_1_82 (ec91734_2864_1_730 P) ec91734_2864_1_663 (ec91734_2864_1_1832 P)) (ec91734_2864_1_1634 P (ec91734_2864_1_165 P) ec91734_2864_1_933 (nat_lit 2) (ec91734_2864_1_1820 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec91734_2864_1_112 P) ec91734_2864_1_75 (@Eq.refl.{1} Bool Bool.true)).2.2.1))

omit h in
theorem ec91734_2864_1_1981 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1574 P u) (Nat.add (nat_lit 0) ec91734_2864_1_315) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1583 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1372 P u) (nat_lit 0) ec91734_2864_1_315 (ec91734_2864_1_1582 P u) (ec91734_2864_1_1788 P u) (ec91734_2864_1_1941 P u)

omit h in
theorem ec91734_2864_1_1983 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1574 P u) ec91734_2864_1_930 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1574 P u) (Nat.add ec91734_2864_1_407 ec91734_2864_1_930) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1581 P u ec91734_2864_1_407 ec91734_2864_1_930 Bool.false Bool.false (ec91734_2864_1_1981 P u)

omit h in
theorem ec91734_2864_1_1984 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2864_1_667) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_823 ec91734_2864_1_198) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1764 P u ec91734_2864_1_198 ec91734_2864_1_667 (ec91734_2864_1_1104 P u) (ec91734_2864_1_1967 P u)

omit h in
theorem ec91734_2864_1_1986 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) ec91734_2864_1_667 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_823 ec91734_2864_1_198) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1763 P u ec91734_2864_1_198 ec91734_2864_1_667 (ec91734_2864_1_1104 P u) (ec91734_2864_1_1967 P u)

omit h in
theorem ec91734_2864_1_1988 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (ec91734_2864_1_102 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_823 ec91734_2864_1_114) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1763 P u ec91734_2864_1_114 (ec91734_2864_1_102 P u) (ec91734_2864_1_981 P u) (ec91734_2864_1_1985 P u)

omit h in
theorem ec91734_2864_1_1990 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u) ec91734_2864_1_114 (ec91734_2864_1_981 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1766 P u ec91734_2864_1_114 (ec91734_2864_1_102 P u) (ec91734_2864_1_981 P u) (ec91734_2864_1_1985 P u)

omit h in
theorem ec91734_2864_1_1991 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec91734_2864_1_667)) (Nat.mul (nat_lit 100) ec91734_2864_1_967) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1770 P u ec91734_2864_1_667 ec91734_2864_1_967 (nat_lit 100) (ec91734_2864_1_1984 P u)

omit h in
theorem ec91734_2864_1_1992 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec91734_2864_1_667) (Nat.mul (nat_lit 1) ec91734_2864_1_966) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1779 P u (nat_lit 1) (ec91734_2864_1_1986 P u)

omit h in
theorem ec91734_2864_1_1993 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec91734_2864_1_667) (Nat.mul (nat_lit 2) ec91734_2864_1_966) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1779 P u (nat_lit 2) (ec91734_2864_1_1986 P u)

omit h in
theorem ec91734_2864_1_1995 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1259 P) (Nat.add ec91734_2864_1_778 ec91734_2864_1_816) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1964 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2864_1_1259 P) ec91734_2864_1_741 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_1259 P) ec91734_2864_1_792 (ec91734_2864_1_165 P) ec91734_2864_1_505 ec91734_2864_1_442 (ec91734_2864_1_1260 P ec91734_2864_1_81 ec91734_2864_1_792 (ec91734_2864_1_697 P) (ec91734_2864_1_1264 P)) (ec91734_2864_1_1263 P ec91734_2864_1_32 (ec91734_2864_1_165 P) ec91734_2864_1_409 (ec91734_2864_1_1544 P)) (ec91734_2864_1_1792 P)))

omit h in
theorem ec91734_2864_1_1997 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec91734_2864_1_684 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_823 ec91734_2864_1_46) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1764 P u ec91734_2864_1_46 (ec91734_2864_1_684 P u) ec91734_2864_1_437 (ec91734_2864_1_1990 P u)

omit h in
theorem ec91734_2864_1_1998 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u) ec91734_2864_1_46 ec91734_2864_1_437 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1766 P u ec91734_2864_1_46 (ec91734_2864_1_684 P u) ec91734_2864_1_437 (ec91734_2864_1_1990 P u)

omit h in
theorem ec91734_2864_1_1999 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (ec91734_2864_1_684 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_823 ec91734_2864_1_46) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1763 P u ec91734_2864_1_46 (ec91734_2864_1_684 P u) ec91734_2864_1_437 (ec91734_2864_1_1990 P u)

omit h in
theorem ec91734_2864_1_2000 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec91734_2864_1_102 P u))) (Nat.mul (nat_lit 2) ec91734_2864_1_938) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1770 P u (ec91734_2864_1_102 P u) ec91734_2864_1_938 (nat_lit 2) (ec91734_2864_1_1989 P u)

omit h in
theorem ec91734_2864_1_2001 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec91734_2864_1_102 P u)) (Nat.mul (nat_lit 4) ec91734_2864_1_924) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1771 P u (ec91734_2864_1_102 P u) ec91734_2864_1_924 (nat_lit 4) (ec91734_2864_1_1988 P u)

omit h in
theorem ec91734_2864_1_2003 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) ec91734_2864_1_221 ec91734_2864_1_899 → @LT.lt.{0} Real Real.instLT ec91734_2864_1_708 ec91734_2864_1_221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_984 ec91734_2864_1_899) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1772 P u ec91734_2864_1_708 ec91734_2864_1_221 ec91734_2864_1_984 ec91734_2864_1_899 (ec91734_2864_1_1991 P u)

omit h in
theorem ec91734_2864_1_2005 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1715 P u) (Nat.add ec91734_2864_1_723 ec91734_2864_1_1328) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1722 P u ec91734_2864_1_723 ec91734_2864_1_1328 Bool.true Bool.false (ec91734_2864_1_1721 P u ec91734_2864_1_681 Bool.true (nat_lit 10) (ec91734_2864_1_1717 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_170 P u) (nat_lit 0) ec91734_2864_1_641 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1715 P u)) (ec91734_2864_1_1842 P u) (ec91734_2864_1_978 P u))) (ec91734_2864_1_1873 P u)

omit h in
theorem ec91734_2864_1_2006 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_244 (ec91734_2864_1_270 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_325 (ec91734_2864_1_1181 P) ec91734_2864_1_1157 ec91734_2864_1_244 (ec91734_2864_1_270 P) ec91734_2864_1_388 ec91734_2864_1_516 (ec91734_2864_1_1273 P ec91734_2864_1_134 ec91734_2864_1_342 (nat_lit 3519) (ec91734_2864_1_1263 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_2864_1_1617 P))) (ec91734_2864_1_1272 P (ec91734_2864_1_165 P) ec91734_2864_1_384 (nat_lit 256) (ec91734_2864_1_1260 P ec91734_2864_1_32 (ec91734_2864_1_165 P) ec91734_2864_1_409 (ec91734_2864_1_1544 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_1995 P)

omit h in
theorem ec91734_2864_1_2008 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_707 P) (ec91734_2864_1_676 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1194 ec91734_2864_1_990) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1774 P u (ec91734_2864_1_707 P) (ec91734_2864_1_676 P) ec91734_2864_1_1194 ec91734_2864_1_990 (ec91734_2864_1_1811 P u) (ec91734_2864_1_1965 P u)

omit h in
theorem ec91734_2864_1_2009 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1194 ec91734_2864_1_990) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2008 P u (ec91734_2864_1_682 P)

omit h in
theorem ec91734_2864_1_2010 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1048 P) (Nat.add ec91734_2864_1_366 ec91734_2864_1_492) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1048 P) ec91734_2864_1_244 (ec91734_2864_1_270 P) ec91734_2864_1_366 ec91734_2864_1_492 (ec91734_2864_1_1061 P ec91734_2864_1_134 ec91734_2864_1_301 (nat_lit 3519) (ec91734_2864_1_1052 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_2864_1_1542 P))) (ec91734_2864_1_1058 P (ec91734_2864_1_165 P) ec91734_2864_1_442 (nat_lit 256) (ec91734_2864_1_1045 P ec91734_2864_1_32 (ec91734_2864_1_165 P) ec91734_2864_1_409 (ec91734_2864_1_1471 P))) (ec91734_2864_1_2006 P)

omit h in
theorem ec91734_2864_1_2011 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec91734_2864_1_134) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec91734_2864_1_823 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1764 P u (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820654400)) (ec91734_2864_1_1998 P u)

omit h in
theorem ec91734_2864_1_2012 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7378697629483820654400) ec91734_2864_1_823 (ec91734_2864_1_1761 P u)) ec91734_2864_1_134 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_823 (nat_lit 1)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1763 P u (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7378697629483820654400)) (ec91734_2864_1_1998 P u)

omit h in
theorem ec91734_2864_1_2015 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (ec91734_2864_1_684 P u) ec91734_2864_1_895 → @Eq.{1} Real (ec91734_2864_1_684 P u) (ec91734_2864_1_174 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_970 ec91734_2864_1_895) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2864_1_1762 P u) (ec91734_2864_1_174 P u) (ec91734_2864_1_684 P u) ec91734_2864_1_970 ec91734_2864_1_895 (ec91734_2864_1_2000 P u)

omit h in
theorem ec91734_2864_1_2016 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1048 P) ec91734_2864_1_811 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1048 P) (Nat.add ec91734_2864_1_749 ec91734_2864_1_811) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1048 P) ec91734_2864_1_749 ec91734_2864_1_811 Bool.true Bool.false (ec91734_2864_1_2010 P)

omit h in
theorem ec91734_2864_1_2017 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (ec91734_2864_1_1507 P u) ec91734_2864_1_1023 → @LT.lt.{0} Real Real.instLT (ec91734_2864_1_684 P u) (ec91734_2864_1_1507 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_897 ec91734_2864_1_1023) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1772 P u (ec91734_2864_1_684 P u) (ec91734_2864_1_1507 P u) ec91734_2864_1_897 ec91734_2864_1_1023 (ec91734_2864_1_1997 P u)

omit h in
theorem ec91734_2864_1_2018 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1377 P) (Nat.add ec91734_2864_1_913 ec91734_2864_1_1110) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1973 P (ec91734_2864_1_1390 P ec91734_2864_1_1078 Bool.false (nat_lit 163839) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2864_1_1377 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_172 P) ec91734_2864_1_68) (ec91734_2864_1_946 P) ec91734_2864_1_891 ec91734_2864_1_478 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_2864_1_1377 P) (ec91734_2864_1_172 P) ec91734_2864_1_68 ec91734_2864_1_608 ec91734_2864_1_579 (ec91734_2864_1_1378 P ec91734_2864_1_169 (ec91734_2864_1_172 P) (ec91734_2864_1_1238 P) (ec91734_2864_1_1383 P)) (ec91734_2864_1_1378 P ec91734_2864_1_121 ec91734_2864_1_68 (ec91734_2864_1_1121 P) (ec91734_2864_1_1607 P))) (ec91734_2864_1_1384 P ec91734_2864_1_40 (ec91734_2864_1_946 P) ec91734_2864_1_375 (ec91734_2864_1_1685 P)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec91734_2864_1_916 P) (ec91734_2864_1_103 P) Bool.false (nat_lit 1) (nat_lit 20) (ec91734_2864_1_1155 P) (@Eq.refl.{1} Bool Bool.true)).2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec91734_2864_1_123 (ec91734_2864_1_627 P) ec91734_2864_1_838 (ec91734_2864_1_103 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_184 (nat_lit 0) (ec91734_2864_1_1405 P) (ec91734_2864_1_760 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_1131 P Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_725 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec91734_2864_1_264 (ec91734_2864_1_760 P) (ec91734_2864_1_1242 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_660 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec91734_2864_1_1796 P) (ec91734_2864_1_61 P))) (ec91734_2864_1_1560 P))))))

omit h in
theorem ec91734_2864_1_2019 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1150 ec91734_2864_1_1292) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1890 P u (ec91734_2864_1_1670 P u ec91734_2864_1_1275 Bool.false (nat_lit 24) (ec91734_2864_1_1669 P u (ec91734_2864_1_103 P) (ec91734_2864_1_944 P) ec91734_2864_1_878 ec91734_2864_1_960 (ec91734_2864_1_1662 P u ec91734_2864_1_335 (ec91734_2864_1_103 P) (ec91734_2864_1_1352 P u) (ec91734_2864_1_1819 P u)) (ec91734_2864_1_1668 P u (ec91734_2864_1_916 P) ec91734_2864_1_922 (nat_lit 20) (ec91734_2864_1_1661 P u ec91734_2864_1_528 (ec91734_2864_1_916 P) (ec91734_2864_1_1506 P u) (ec91734_2864_1_1805 P u))) (ec91734_2864_1_1424 P)))

omit h in
theorem ec91734_2864_1_2021 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec91734_2864_1_134)) (Nat.mul (nat_lit 18446744073709551616) ec91734_2864_1_863) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1770 P u ec91734_2864_1_134 ec91734_2864_1_863 (nat_lit 18446744073709551616) (ec91734_2864_1_2011 P u)

omit h in
theorem ec91734_2864_1_2022 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec91734_2864_1_134) (Nat.mul (nat_lit 70) ec91734_2864_1_875) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1771 P u ec91734_2864_1_134 ec91734_2864_1_875 (nat_lit 70) (ec91734_2864_1_2012 P u)

omit h in
theorem ec91734_2864_1_2023 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2864_1_1416) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1768 P u ec91734_2864_1_1416 Bool.false (nat_lit 99) (ec91734_2864_1_2009 P u)

omit h in
theorem ec91734_2864_1_2025 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1574 P u) (Nat.add ec91734_2864_1_407 ec91734_2864_1_930) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1983 P u (ec91734_2864_1_1829 P u)

omit h in
theorem ec91734_2864_1_2026 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) ec91734_2864_1_1585 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1486 ec91734_2864_1_1585) (Bool.or Bool.false Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1672 P u ec91734_2864_1_1486 ec91734_2864_1_1585 Bool.false Bool.true (ec91734_2864_1_2019 P u)

omit h in
theorem ec91734_2864_1_2027 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2864_1_217 P) (ec91734_2864_1_748 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1063 ec91734_2864_1_1116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1914 P u (ec91734_2864_1_1763 P u ec91734_2864_1_677 (ec91734_2864_1_748 P) (ec91734_2864_1_1736 P u) (ec91734_2864_1_1848 P u))

omit h in
theorem ec91734_2864_1_2028 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1063 ec91734_2864_1_1116) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2027 P u (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.false (ec91734_2864_1_144 P) (ec91734_2864_1_705 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.length_bound P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec91734_2864_1_28 P)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_683 P) (ec91734_2864_1_748 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec91734_2864_1_112 P) ec91734_2864_1_75 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec91734_2864_1_748 P) (ec91734_2864_1_683 P) (ec91734_2864_1_717 P))))

omit h in
theorem ec91734_2864_1_2029 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) (Nat.add ec91734_2864_1_1356 ec91734_2864_1_1565) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1633 P ec91734_2864_1_1356 ec91734_2864_1_1565 Bool.false Bool.false (ec91734_2864_1_1632 P ec91734_2864_1_1345 Bool.false (nat_lit 63) (ec91734_2864_1_1628 P (ec91734_2864_1_204 P) (ec91734_2864_1_693 P) ec91734_2864_1_986 ec91734_2864_1_998 (ec91734_2864_1_1629 P (ec91734_2864_1_91 P) ec91734_2864_1_973 (nat_lit 230) (ec91734_2864_1_1624 P ec91734_2864_1_487 (ec91734_2864_1_91 P) (ec91734_2864_1_1499 P) (ec91734_2864_1_1810 P))) (ec91734_2864_1_1623 P ec91734_2864_1_582 (ec91734_2864_1_693 P) (ec91734_2864_1_1519 P) (ec91734_2864_1_1803 P)) (ec91734_2864_1_565 P))) (ec91734_2864_1_1928 P)

omit h in
theorem ec91734_2864_1_2030 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add (nat_lit 0) ec91734_2864_1_875) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1772 P u OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_134 (nat_lit 0) ec91734_2864_1_875 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1762 P u)) (ec91734_2864_1_2012 P u)

omit h in
theorem ec91734_2864_1_2031 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add (nat_lit 0) ec91734_2864_1_875) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2030 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h in
theorem ec91734_2864_1_2032 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (ec91734_2864_1_729 P) ec91734_2864_1_1194 → @LT.lt.{0} Real Real.instLT ec91734_2864_1_227 (ec91734_2864_1_729 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_893 ec91734_2864_1_1194) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1772 P u ec91734_2864_1_227 (ec91734_2864_1_729 P) ec91734_2864_1_893 ec91734_2864_1_1194 (ec91734_2864_1_2021 P u)

omit h in
theorem ec91734_2864_1_2033 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1048 P) (Nat.add ec91734_2864_1_749 ec91734_2864_1_811) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2016 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2864_1_1048 P) ec91734_2864_1_734 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_1048 P) (ec91734_2864_1_165 P) (ec91734_2864_1_91 P) ec91734_2864_1_384 ec91734_2864_1_503 (ec91734_2864_1_1052 P ec91734_2864_1_32 (ec91734_2864_1_165 P) ec91734_2864_1_409 (ec91734_2864_1_1471 P)) (ec91734_2864_1_1045 P ec91734_2864_1_81 (ec91734_2864_1_91 P) (ec91734_2864_1_697 P) (ec91734_2864_1_1046 P)) (ec91734_2864_1_1794 P)))

omit h in
theorem ec91734_2864_1_2034 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) ec91734_2864_1_1382 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1426 ec91734_2864_1_1382) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1767 P u ec91734_2864_1_1426 ec91734_2864_1_1382 Bool.false Bool.false (ec91734_2864_1_2023 P u)

omit h in
theorem ec91734_2864_1_2035 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_1364 ec91734_2864_1_1161) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1700 P u ec91734_2864_1_1364 ec91734_2864_1_1161 Bool.false Bool.false (ec91734_2864_1_1704 P u ec91734_2864_1_1353 Bool.false (nat_lit 1) (ec91734_2864_1_1703 P u (ec91734_2864_1_837 P) (ec91734_2864_1_798 P) ec91734_2864_1_985 ec91734_2864_1_1012 (ec91734_2864_1_1697 P u ec91734_2864_1_618 (ec91734_2864_1_837 P) (ec91734_2864_1_1674 P u) (ec91734_2864_1_1793 P u)) (ec91734_2864_1_1699 P u ec91734_2864_1_642 (ec91734_2864_1_798 P) (ec91734_2864_1_1683 P u) (ec91734_2864_1_1696 P u)) (ec91734_2864_1_808 P))) (ec91734_2864_1_1974 P u)

omit h in
theorem ec91734_2864_1_2037 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_862 ec91734_2864_1_931) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2036 P u (ec91734_2864_1_563 P u)

omit h in
theorem ec91734_2864_1_2039 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2864_1_1410) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1768 P u ec91734_2864_1_1410 Bool.false (nat_lit 99) (ec91734_2864_1_2028 P u)

omit h in
theorem ec91734_2864_1_2040 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_244 (ec91734_2864_1_176 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_325 (ec91734_2864_1_935 P) (Nat.add ec91734_2864_1_749 ec91734_2864_1_811) ec91734_2864_1_244 (ec91734_2864_1_176 P) ec91734_2864_1_388 (Nat.mul (nat_lit 256) ec91734_2864_1_505) (ec91734_2864_1_1058 P ec91734_2864_1_134 ec91734_2864_1_342 (nat_lit 3519) (ec91734_2864_1_1045 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124)) (ec91734_2864_1_1542 P))) (ec91734_2864_1_1061 P (ec91734_2864_1_91 P) ec91734_2864_1_505 (nat_lit 256) (ec91734_2864_1_1052 P ec91734_2864_1_81 (ec91734_2864_1_91 P) (ec91734_2864_1_697 P) (ec91734_2864_1_1046 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2033 P)

omit h in
theorem ec91734_2864_1_2041 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.mul (Nat.succ (nat_lit 1844674407370955161389)) ec91734_2864_1_905) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1768 P u ec91734_2864_1_905 Bool.true (nat_lit 1844674407370955161389) (ec91734_2864_1_2031 P u)

omit h in
theorem ec91734_2864_1_2042 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1574 P u) (Nat.add ec91734_2864_1_551 ec91734_2864_1_1076) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1581 P u ec91734_2864_1_551 ec91734_2864_1_1076 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1574 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_170 P u) (nat_lit 0) ec91734_2864_1_401 (ec91734_2864_1_1582 P u) (ec91734_2864_1_1780 P u) (ec91734_2864_1_978 P u)) (ec91734_2864_1_2025 P u)

omit h in
theorem ec91734_2864_1_2043 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2864_1_1268) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1746 P u ec91734_2864_1_1268 Bool.false (nat_lit 99) (ec91734_2864_1_2037 P u)

omit h in
theorem ec91734_2864_1_2044 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_1221 ec91734_2864_1_1518) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1875 P u (ec91734_2864_1_1884 P u)

omit h in
theorem ec91734_2864_1_2046 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1227 P) (Nat.add ec91734_2864_1_387 ec91734_2864_1_581) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1227 P) ec91734_2864_1_244 (ec91734_2864_1_176 P) ec91734_2864_1_387 ec91734_2864_1_581 (ec91734_2864_1_1230 P ec91734_2864_1_134 ec91734_2864_1_314 (nat_lit 3519) (ec91734_2864_1_1223 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec91734_2864_1_1608 P))) (ec91734_2864_1_1229 P (ec91734_2864_1_91 P) ec91734_2864_1_535 (nat_lit 256) (ec91734_2864_1_1225 P ec91734_2864_1_124 (ec91734_2864_1_91 P) (ec91734_2864_1_980 P) (ec91734_2864_1_1224 P))) (ec91734_2864_1_2040 P)

omit h in
theorem ec91734_2864_1_2048 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1222 P) (Nat.add ec91734_2864_1_368 ec91734_2864_1_508) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1222 P) ec91734_2864_1_244 (ec91734_2864_1_176 P) ec91734_2864_1_368 ec91734_2864_1_508 (ec91734_2864_1_1232 P ec91734_2864_1_134 ec91734_2864_1_322 (nat_lit 3519) (ec91734_2864_1_1220 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3474024)) (ec91734_2864_1_1594 P))) (ec91734_2864_1_1231 P (ec91734_2864_1_91 P) ec91734_2864_1_362 (nat_lit 256) (ec91734_2864_1_1218 P ec91734_2864_1_42 (ec91734_2864_1_91 P) ec91734_2864_1_376 (ec91734_2864_1_1531 P))) (ec91734_2864_1_2040 P)

omit h in
theorem ec91734_2864_1_2049 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1227 P) (Nat.mul (Nat.succ (nat_lit 299)) ec91734_2864_1_781) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1233 P ec91734_2864_1_781 Bool.true (nat_lit 299) (ec91734_2864_1_2046 P)

omit h in
theorem ec91734_2864_1_2050 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1222 P) (Nat.mul (Nat.succ (nat_lit 229)) ec91734_2864_1_757) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1228 P ec91734_2864_1_757 Bool.true (nat_lit 229) (ec91734_2864_1_2048 P)

omit h in
theorem ec91734_2864_1_2051 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) ec91734_2864_1_1502 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1425 ec91734_2864_1_1502) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1767 P u ec91734_2864_1_1425 ec91734_2864_1_1502 Bool.false Bool.false (ec91734_2864_1_2039 P u)

omit h in
theorem ec91734_2864_1_2052 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1227 P) ec91734_2864_1_850 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1227 P) (Nat.add ec91734_2864_1_847 ec91734_2864_1_850) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1227 P) ec91734_2864_1_847 ec91734_2864_1_850 Bool.true Bool.false (ec91734_2864_1_2049 P)

omit h in
theorem ec91734_2864_1_2054 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1222 P) ec91734_2864_1_856 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1222 P) (Nat.add ec91734_2864_1_812 ec91734_2864_1_856) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1222 P) ec91734_2864_1_812 ec91734_2864_1_856 Bool.true Bool.false (ec91734_2864_1_2050 P)

omit h in
theorem ec91734_2864_1_2055 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) ec91734_2864_1_1541 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_947 ec91734_2864_1_1541) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1767 P u ec91734_2864_1_947 ec91734_2864_1_1541 Bool.true Bool.true (ec91734_2864_1_2041 P u)

omit h in
theorem ec91734_2864_1_2056 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) ec91734_2864_1_1293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1284 ec91734_2864_1_1293) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1743 P u ec91734_2864_1_1284 ec91734_2864_1_1293 Bool.false Bool.false (ec91734_2864_1_2043 P u)

omit h in
theorem ec91734_2864_1_2057 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec91734_2864_1_1372 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec91734_2864_1_1430 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1944 P u (ec91734_2864_1_274 (ec91734_2864_1_1564 P u) (Nat.add ec91734_2864_1_930 ec91734_2864_1_533) (ec91734_2864_1_1372 P u) (ec91734_2864_1_1430 P u) ec91734_2864_1_315 ec91734_2864_1_514 (ec91734_2864_1_1788 P u) (ec91734_2864_1_1753 P u) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec91734_2864_1_1581 P u ec91734_2864_1_930 ec91734_2864_1_533 Bool.false Bool.false (ec91734_2864_1_1829 P u) (ec91734_2864_1_1583 P u (ec91734_2864_1_231 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_401 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2864_1_1574 P u) (ec91734_2864_1_170 P u) ec91734_2864_1_401 (ec91734_2864_1_1780 P u)) (ec91734_2864_1_1580 P u) (ec91734_2864_1_119 (ec91734_2864_1_470 P u) ec91734_2864_1_175 (ec91734_2864_1_231 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_101 (nat_lit 0) (ec91734_2864_1_126 (ec91734_2864_1_470 P u) (nat_lit 1) (ec91734_2864_1_170 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec91734_2864_1_614 P u)) (ec91734_2864_1_637 P u) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_632 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_170 P u) (nat_lit 0) ec91734_2864_1_111 (ec91734_2864_1_637 P u) (ec91734_2864_1_98 (ec91734_2864_1_470 P u) (nat_lit 1) (ec91734_2864_1_170 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (ec91734_2864_1_614 P u)) (ec91734_2864_1_978 P u))))))

omit h in
theorem ec91734_2864_1_2058 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1430 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_333 (ec91734_2864_1_1564 P u) (ec91734_2864_1_560 ec91734_2864_1_1076) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1430 P u) (nat_lit 0) ec91734_2864_1_514 (ec91734_2864_1_1580 P u) (ec91734_2864_1_1753 P u) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2042 P u)

omit h in
theorem ec91734_2864_1_2059 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1227 P) (Nat.add ec91734_2864_1_847 ec91734_2864_1_850) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2052 P (ec91734_2864_1_1233 P ec91734_2864_1_787 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2864_1_1227 P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec91734_2864_1_91 P)) (ec91734_2864_1_688 P) ec91734_2864_1_568 ec91734_2864_1_419 (ec91734_2864_1_1230 P (ec91734_2864_1_91 P) ec91734_2864_1_495 (nat_lit 300) (ec91734_2864_1_1223 P ec91734_2864_1_124 (ec91734_2864_1_91 P) (ec91734_2864_1_980 P) (ec91734_2864_1_1224 P))) (ec91734_2864_1_1225 P ec91734_2864_1_54 (ec91734_2864_1_688 P) ec91734_2864_1_386 (ec91734_2864_1_1528 P)) (ec91734_2864_1_559 P).2.1))

omit h in
theorem ec91734_2864_1_2060 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_217 P) (ec91734_2864_1_1467 P u)) (Nat.add ec91734_2864_1_1060 ec91734_2864_1_1082) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1916 P u (ec91734_2864_1_1864 P u)

omit h in
theorem ec91734_2864_1_2061 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1222 P) (Nat.add ec91734_2864_1_812 ec91734_2864_1_856) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2054 P (ec91734_2864_1_1228 P ec91734_2864_1_773 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2864_1_1222 P) (ec91734_2864_1_204 P) (ec91734_2864_1_693 P) ec91734_2864_1_520 ec91734_2864_1_534 (ec91734_2864_1_1232 P (ec91734_2864_1_91 P) ec91734_2864_1_405 (nat_lit 230) (ec91734_2864_1_1220 P ec91734_2864_1_42 (ec91734_2864_1_91 P) ec91734_2864_1_376 (ec91734_2864_1_1531 P))) (ec91734_2864_1_1218 P ec91734_2864_1_125 (ec91734_2864_1_693 P) (ec91734_2864_1_669 P) (ec91734_2864_1_1226 P)) (ec91734_2864_1_565 P)))

omit h in
theorem ec91734_2864_1_2064 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec91734_2864_1_1430 P u))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec91734_2864_1_789 P))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec91734_2864_1_1430 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 3) (ec91734_2864_1_789 P)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_80 (nat_lit 3) (ec91734_2864_1_1430 P u) (ec91734_2864_1_789 P) (ec91734_2864_1_2058 P u)

omit h in
theorem ec91734_2864_1_2065 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT ec91734_2864_1_227 (ec91734_2864_1_729 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_893 ec91734_2864_1_1194) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2032 P u (ec91734_2864_1_1811 P u)

omit h in
theorem ec91734_2864_1_2074 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (ec91734_2864_1_1126 P) (ec91734_2864_1_1440 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2864_1_1430 P u) (ec91734_2864_1_843 P) → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2864_1_1430 P u) (ec91734_2864_1_843 P)) (ec91734_2864_1_1440 P u) (ec91734_2864_1_1126 P) (ec91734_2864_1_2064 P u)

omit h in
theorem ec91734_2864_1_2076 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_210 (ec91734_2864_1_724 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3474024) ec91734_2864_1_183 (ec91734_2864_1_1108 P) (Nat.add ec91734_2864_1_812 ec91734_2864_1_856) ec91734_2864_1_210 (ec91734_2864_1_724 P) (Nat.mul (nat_lit 404685) ec91734_2864_1_287) (Nat.mul (nat_lit 128) ec91734_2864_1_525) (ec91734_2864_1_1231 P ec91734_2864_1_134 ec91734_2864_1_287 (nat_lit 404685) (ec91734_2864_1_1218 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3474024)) (ec91734_2864_1_1594 P))) (ec91734_2864_1_1232 P (ec91734_2864_1_693 P) ec91734_2864_1_525 (nat_lit 128) (ec91734_2864_1_1220 P ec91734_2864_1_125 (ec91734_2864_1_693 P) (ec91734_2864_1_669 P) (ec91734_2864_1_1226 P))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2061 P)

omit h in
theorem ec91734_2864_1_2077 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_247 (ec91734_2864_1_726 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4531024) ec91734_2864_1_191 (ec91734_2864_1_1109 P) (Nat.add ec91734_2864_1_847 ec91734_2864_1_850) ec91734_2864_1_247 (ec91734_2864_1_726 P) (Nat.mul (nat_lit 263925) ec91734_2864_1_297) (Nat.mul (nat_lit 64) ec91734_2864_1_372) (ec91734_2864_1_1229 P ec91734_2864_1_134 ec91734_2864_1_297 (nat_lit 263925) (ec91734_2864_1_1225 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4531024)) (ec91734_2864_1_1608 P))) (ec91734_2864_1_1230 P (ec91734_2864_1_688 P) ec91734_2864_1_372 (nat_lit 64) (ec91734_2864_1_1223 P ec91734_2864_1_54 (ec91734_2864_1_688 P) ec91734_2864_1_386 (ec91734_2864_1_1528 P))) (nat_lit 3) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2059 P)

omit h in
theorem ec91734_2864_1_2078 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1420 ec91734_2864_1_1367) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1743 P u ec91734_2864_1_1420 ec91734_2864_1_1367 Bool.false Bool.false (ec91734_2864_1_1746 P u ec91734_2864_1_1403 Bool.false (nat_lit 99) (ec91734_2864_1_1742 P u (ec91734_2864_1_837 P) (ec91734_2864_1_798 P) ec91734_2864_1_1066 ec91734_2864_1_1097 (ec91734_2864_1_1741 P u ec91734_2864_1_639 (ec91734_2864_1_837 P) (ec91734_2864_1_1682 P u) (ec91734_2864_1_1817 P u)) (ec91734_2864_1_1739 P u ec91734_2864_1_698 (ec91734_2864_1_798 P) (ec91734_2864_1_1726 P u) (ec91734_2864_1_1738 P u)) (ec91734_2864_1_808 P))) (ec91734_2864_1_1977 P u)

omit h in
theorem ec91734_2864_1_2079 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1600 P u) (Nat.add (nat_lit 0) ec91734_2864_1_500) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1600 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1430 P u) (nat_lit 0) ec91734_2864_1_500 (ec91734_2864_1_1603 P u) (ec91734_2864_1_1598 P u ec91734_2864_1_85 (ec91734_2864_1_1430 P u) (ec91734_2864_1_1491 P u) (ec91734_2864_1_1597 P u)) (ec91734_2864_1_2058 P u)

omit h in
theorem ec91734_2864_1_2081 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1600 P u) ec91734_2864_1_1077 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1600 P u) (Nat.add ec91734_2864_1_580 ec91734_2864_1_1077) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1601 P u ec91734_2864_1_580 ec91734_2864_1_1077 Bool.true Bool.false (ec91734_2864_1_2079 P u)

omit h in
theorem ec91734_2864_1_2083 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1204 P) (Nat.add ec91734_2864_1_367 ec91734_2864_1_537) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1204 P) ec91734_2864_1_247 (ec91734_2864_1_726 P) ec91734_2864_1_367 ec91734_2864_1_537 (ec91734_2864_1_1215 P ec91734_2864_1_134 ec91734_2864_1_279 (nat_lit 263925) (ec91734_2864_1_1201 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec91734_2864_1_1606 P))) (ec91734_2864_1_1214 P (ec91734_2864_1_688 P) ec91734_2864_1_400 (nat_lit 64) (ec91734_2864_1_1196 P ec91734_2864_1_44 (ec91734_2864_1_688 P) ec91734_2864_1_390 (ec91734_2864_1_1526 P))) (ec91734_2864_1_2077 P)

omit h in
theorem ec91734_2864_1_2084 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1308 P) (Nat.add ec91734_2864_1_434 ec91734_2864_1_593) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1314 P ec91734_2864_1_210 (ec91734_2864_1_724 P) ec91734_2864_1_434 ec91734_2864_1_593 (ec91734_2864_1_1310 P ec91734_2864_1_134 ec91734_2864_1_338 (nat_lit 404685) (ec91734_2864_1_1306 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 106119299584)) (ec91734_2864_1_1647 P))) (ec91734_2864_1_1313 P (ec91734_2864_1_693 P) ec91734_2864_1_479 (nat_lit 128) (ec91734_2864_1_1304 P ec91734_2864_1_110 (ec91734_2864_1_693 P) (ec91734_2864_1_948 P) (ec91734_2864_1_1303 P))) (ec91734_2864_1_2076 P)

omit h in
theorem ec91734_2864_1_2085 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1341 P) (Nat.add ec91734_2864_1_452 ec91734_2864_1_584) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1341 P) ec91734_2864_1_210 (ec91734_2864_1_724 P) ec91734_2864_1_452 ec91734_2864_1_584 (ec91734_2864_1_1349 P ec91734_2864_1_134 ec91734_2864_1_286 (nat_lit 404685) (ec91734_2864_1_1339 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1619764)) (ec91734_2864_1_1673 P))) (ec91734_2864_1_1350 P (ec91734_2864_1_693 P) ec91734_2864_1_526 (nat_lit 128) (ec91734_2864_1_1342 P ec91734_2864_1_104 (ec91734_2864_1_693 P) (ec91734_2864_1_1015 P) (ec91734_2864_1_1343 P))) (ec91734_2864_1_2076 P)

omit h in
theorem ec91734_2864_1_2086 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1308 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec91734_2864_1_794) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1319 P ec91734_2864_1_794 Bool.true (nat_lit 65535) (ec91734_2864_1_2084 P)

omit h in
theorem ec91734_2864_1_2087 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1204 P) ec91734_2864_1_820 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1204 P) (Nat.add ec91734_2864_1_743 ec91734_2864_1_820) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1204 P) ec91734_2864_1_743 ec91734_2864_1_820 Bool.true Bool.false (ec91734_2864_1_2083 P)

omit h in
theorem ec91734_2864_1_2088 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1341 P) ec91734_2864_1_818 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1341 P) (Nat.add ec91734_2864_1_803 ec91734_2864_1_818) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1341 P) ec91734_2864_1_803 ec91734_2864_1_818 Bool.true Bool.false (ec91734_2864_1_2085 P)

omit h in
theorem ec91734_2864_1_2089 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1308 P) ec91734_2864_1_1025 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1308 P) (Nat.add ec91734_2864_1_854 ec91734_2864_1_1025) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1308 P) ec91734_2864_1_854 ec91734_2864_1_1025 Bool.true Bool.true (ec91734_2864_1_2086 P)

omit h in
theorem ec91734_2864_1_2092 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1341 P) (Nat.add ec91734_2864_1_803 ec91734_2864_1_818) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2088 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2864_1_1341 P) ec91734_2864_1_745 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2864_1_1341 P) (ec91734_2864_1_693 P) (ec91734_2864_1_751 P) ec91734_2864_1_511 ec91734_2864_1_420 (ec91734_2864_1_1339 P ec91734_2864_1_104 (ec91734_2864_1_693 P) (ec91734_2864_1_1015 P) (ec91734_2864_1_1343 P)) (ec91734_2864_1_1342 P ec91734_2864_1_36 (ec91734_2864_1_751 P) ec91734_2864_1_422 (ec91734_2864_1_1584 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (ec91734_2864_1_662 P))))

omit h in
theorem ec91734_2864_1_2094 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1308 P) (Nat.add ec91734_2864_1_854 ec91734_2864_1_1025) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2089 P (ec91734_2864_1_1319 P ec91734_2864_1_994 Bool.true (nat_lit 127) (ec91734_2864_1_1314 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2864_1_693 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_662 P) ec91734_2864_1_250) ec91734_2864_1_575 ec91734_2864_1_713 (ec91734_2864_1_1310 P (ec91734_2864_1_693 P) ec91734_2864_1_504 (nat_lit 65536) (ec91734_2864_1_1306 P ec91734_2864_1_110 (ec91734_2864_1_693 P) (ec91734_2864_1_948 P) (ec91734_2864_1_1303 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2864_1_1308 P) (ec91734_2864_1_662 P) ec91734_2864_1_250 ec91734_2864_1_413 ec91734_2864_1_369 (ec91734_2864_1_1304 P ec91734_2864_1_37 (ec91734_2864_1_662 P) ec91734_2864_1_421 (ec91734_2864_1_1561 P)) (ec91734_2864_1_1380 P (nat_lit 1048576) (ec91734_2864_1_1684 P))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91734_2864_1_662 P)).2.1 (ec91734_2864_1_66 P ec91734_2864_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 115))).1)))

omit h in
theorem ec91734_2864_1_2095 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_692 P u) ec91734_2864_1_712) (Nat.add ec91734_2864_1_1101 ec91734_2864_1_996) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1773 P u (ec91734_2864_1_692 P u) ec91734_2864_1_712 ec91734_2864_1_1101 ec91734_2864_1_996 (ec91734_2864_1_1763 P u ec91734_2864_1_649 (ec91734_2864_1_692 P u) (ec91734_2864_1_1730 P u) (ec91734_2864_1_1854 P u)) (ec91734_2864_1_1993 P u)

omit h in
theorem ec91734_2864_1_2097 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) (Nat.add ec91734_2864_1_1249 ec91734_2864_1_1427) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1887 P (ec91734_2864_1_1979 P)

omit h in
theorem ec91734_2864_1_2098 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1204 P) (Nat.add ec91734_2864_1_743 ec91734_2864_1_820) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2087 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2864_1_1204 P) ec91734_2864_1_762 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_1204 P) (ec91734_2864_1_688 P) (ec91734_2864_1_65 P) ec91734_2864_1_427 ec91734_2864_1_523 (ec91734_2864_1_1201 P ec91734_2864_1_44 (ec91734_2864_1_688 P) ec91734_2864_1_390 (ec91734_2864_1_1526 P)) (ec91734_2864_1_1196 P ec91734_2864_1_97 (ec91734_2864_1_65 P) (ec91734_2864_1_977 P) (ec91734_2864_1_1202 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec91734_2864_1_660 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec91734_2864_1_61 P) (ec91734_2864_1_1796 P))))

omit h in
theorem ec91734_2864_1_2099 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_210 (ec91734_2864_1_782 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1619764) ec91734_2864_1_182 (ec91734_2864_1_1282 P) (Nat.add ec91734_2864_1_803 ec91734_2864_1_818) ec91734_2864_1_210 (ec91734_2864_1_782 P) (Nat.mul (nat_lit 404685) ec91734_2864_1_278) (Nat.mul (nat_lit 128) ec91734_2864_1_394) (ec91734_2864_1_1350 P ec91734_2864_1_134 ec91734_2864_1_278 (nat_lit 404685) (ec91734_2864_1_1342 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1619764)) (ec91734_2864_1_1673 P))) (ec91734_2864_1_1349 P (ec91734_2864_1_751 P) ec91734_2864_1_394 (nat_lit 128) (ec91734_2864_1_1339 P ec91734_2864_1_36 (ec91734_2864_1_751 P) ec91734_2864_1_422 (ec91734_2864_1_1584 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2092 P)

omit h in
theorem ec91734_2864_1_2101 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_692 P u) (ec91734_2864_1_188 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1093 ec91734_2864_1_959) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1774 P u (ec91734_2864_1_692 P u) (ec91734_2864_1_188 P u) ec91734_2864_1_1093 ec91734_2864_1_959 (ec91734_2864_1_1764 P u ec91734_2864_1_649 (ec91734_2864_1_692 P u) (ec91734_2864_1_1730 P u) (ec91734_2864_1_1854 P u)) (ec91734_2864_1_2001 P u)

omit h in
theorem ec91734_2864_1_2102 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1093 ec91734_2864_1_959) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2101 P u (ec91734_2864_1_563 P u)

omit h in
theorem ec91734_2864_1_2103 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) ec91734_2864_1_1626 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) (Nat.add ec91734_2864_1_1530 ec91734_2864_1_1626) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1633 P ec91734_2864_1_1530 ec91734_2864_1_1626 Bool.true Bool.false (ec91734_2864_1_2097 P)

omit h in
theorem ec91734_2864_1_2104 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_212 (ec91734_2864_1_662 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 106119299584) ec91734_2864_1_168 (ec91734_2864_1_1256 P) (Nat.add ec91734_2864_1_854 ec91734_2864_1_1025) ec91734_2864_1_212 (ec91734_2864_1_662 P) (Nat.mul (nat_lit 206150144) ec91734_2864_1_345) (ec91734_2864_1_258 ec91734_2864_1_37) (ec91734_2864_1_1380 P (nat_lit 206150144) (ec91734_2864_1_1684 P)) (ec91734_2864_1_1306 P ec91734_2864_1_37 (ec91734_2864_1_662 P) ec91734_2864_1_421 (ec91734_2864_1_1561 P)) (nat_lit 127) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2094 P)

omit h in
theorem ec91734_2864_1_2105 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_879 ec91734_2864_1_1079) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1951 P u (ec91734_2864_1_1938 P u)

omit h in
theorem ec91734_2864_1_2106 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_247 (ec91734_2864_1_141 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_267 (ec91734_2864_1_1102 P) (Nat.add ec91734_2864_1_743 ec91734_2864_1_820) ec91734_2864_1_247 (ec91734_2864_1_141 P) ec91734_2864_1_455 (Nat.mul (nat_lit 64) ec91734_2864_1_513) (ec91734_2864_1_1214 P ec91734_2864_1_134 ec91734_2864_1_288 (nat_lit 263925) (ec91734_2864_1_1196 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec91734_2864_1_1606 P))) (ec91734_2864_1_1215 P (ec91734_2864_1_65 P) ec91734_2864_1_513 (nat_lit 64) (ec91734_2864_1_1201 P ec91734_2864_1_97 (ec91734_2864_1_65 P) (ec91734_2864_1_977 P) (ec91734_2864_1_1202 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2098 P)

omit h in
theorem ec91734_2864_1_2108 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1039 P) (Nat.add ec91734_2864_1_367 ec91734_2864_1_573) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1039 P) ec91734_2864_1_247 (ec91734_2864_1_141 P) ec91734_2864_1_367 ec91734_2864_1_573 (ec91734_2864_1_1051 P ec91734_2864_1_134 ec91734_2864_1_279 (nat_lit 263925) (ec91734_2864_1_1033 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec91734_2864_1_1539 P))) (ec91734_2864_1_1047 P (ec91734_2864_1_65 P) ec91734_2864_1_523 (nat_lit 64) (ec91734_2864_1_1027 P ec91734_2864_1_97 (ec91734_2864_1_65 P) (ec91734_2864_1_716 P) (ec91734_2864_1_1028 P))) (ec91734_2864_1_2106 P)

omit h in
theorem ec91734_2864_1_2109 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1411 P) (Nat.add ec91734_2864_1_494 ec91734_2864_1_648) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1422 P ec91734_2864_1_210 (ec91734_2864_1_782 P) ec91734_2864_1_494 ec91734_2864_1_648 (ec91734_2864_1_1421 P ec91734_2864_1_134 ec91734_2864_1_416 (nat_lit 404685) (ec91734_2864_1_1412 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16525320)) (ec91734_2864_1_1724 P))) (ec91734_2864_1_1423 P (ec91734_2864_1_751 P) ec91734_2864_1_634 (nat_lit 128) (ec91734_2864_1_1415 P ec91734_2864_1_209 (ec91734_2864_1_751 P) ec91734_2864_1_1119 (ec91734_2864_1_1413 P))) (ec91734_2864_1_2099 P)

omit h in
theorem ec91734_2864_1_2110 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1039 P) ec91734_2864_1_809 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1039 P) (Nat.add ec91734_2864_1_788 ec91734_2864_1_809) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1039 P) ec91734_2864_1_788 ec91734_2864_1_809 Bool.true Bool.false (ec91734_2864_1_2108 P)

omit h in
theorem ec91734_2864_1_2111 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2864_1_1346) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1746 P u ec91734_2864_1_1346 Bool.false (nat_lit 99) (ec91734_2864_1_2105 P u)

omit h in
theorem ec91734_2864_1_2113 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2864_1_1370) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1768 P u ec91734_2864_1_1370 Bool.false (nat_lit 99) (ec91734_2864_1_2102 P u)

omit h in
theorem ec91734_2864_1_2114 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1411 P) (Nat.mul (Nat.succ (nat_lit 9)) ec91734_2864_1_890) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1419 P ec91734_2864_1_890 Bool.true (nat_lit 9) (ec91734_2864_1_2109 P)

omit h in
theorem ec91734_2864_1_2115 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1318 P) (Nat.add ec91734_2864_1_371 ec91734_2864_1_381) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec91734_2864_1_1318 P) ec91734_2864_1_212 (ec91734_2864_1_662 P) ec91734_2864_1_371 ec91734_2864_1_381 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2864_1_1318 P) ec91734_2864_1_134 ec91734_2864_1_336 (nat_lit 206150144) (ec91734_2864_1_1315 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600584)) (ec91734_2864_1_1648 P))) (ec91734_2864_1_1311 P ec91734_2864_1_11 (ec91734_2864_1_662 P) ec91734_2864_1_373 (ec91734_2864_1_1562 P)) (ec91734_2864_1_2104 P)

omit h in
theorem ec91734_2864_1_2116 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1411 P) ec91734_2864_1_604 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1411 P) (Nat.add ec91734_2864_1_951 ec91734_2864_1_604) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1418 P ec91734_2864_1_951 ec91734_2864_1_604 Bool.true Bool.true (ec91734_2864_1_2114 P)

omit h in
theorem ec91734_2864_1_2117 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1318 P) ec91734_2864_1_764 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1318 P) (Nat.add ec91734_2864_1_702 ec91734_2864_1_764) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1318 P) ec91734_2864_1_702 ec91734_2864_1_764 Bool.true Bool.false (ec91734_2864_1_2115 P)

omit h in
theorem ec91734_2864_1_2118 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1039 P) (Nat.add ec91734_2864_1_788 ec91734_2864_1_809) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2110 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2864_1_1039 P) ec91734_2864_1_759 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2864_1_1039 P) (ec91734_2864_1_65 P) (ec91734_2864_1_172 P) ec91734_2864_1_513 ec91734_2864_1_400 (ec91734_2864_1_1033 P ec91734_2864_1_97 (ec91734_2864_1_65 P) (ec91734_2864_1_716 P) (ec91734_2864_1_1028 P)) (ec91734_2864_1_1027 P ec91734_2864_1_44 (ec91734_2864_1_172 P) ec91734_2864_1_390 (ec91734_2864_1_1469 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P))))

omit h in
theorem ec91734_2864_1_2120 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1318 P) (Nat.add ec91734_2864_1_702 ec91734_2864_1_764) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2117 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2864_1_1318 P) (ec91734_2864_1_707 P) (ec91734_2864_1_676 P) ec91734_2864_1_521 ec91734_2864_1_425 (ec91734_2864_1_1315 P ec91734_2864_1_89 (ec91734_2864_1_707 P) (ec91734_2864_1_952 P) (ec91734_2864_1_1322 P)) (ec91734_2864_1_1315 P ec91734_2864_1_11 (ec91734_2864_1_662 P) ec91734_2864_1_373 (ec91734_2864_1_1562 P)) (ec91734_2864_1_682 P))

omit h in
theorem ec91734_2864_1_2121 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_247 (ec91734_2864_1_303 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_267 (ec91734_2864_1_917 P) (Nat.add ec91734_2864_1_788 ec91734_2864_1_809) ec91734_2864_1_247 (ec91734_2864_1_303 P) ec91734_2864_1_455 (Nat.mul (nat_lit 64) ec91734_2864_1_427) (ec91734_2864_1_1047 P ec91734_2864_1_134 ec91734_2864_1_288 (nat_lit 263925) (ec91734_2864_1_1027 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1056212)) (ec91734_2864_1_1539 P))) (ec91734_2864_1_1051 P (ec91734_2864_1_172 P) ec91734_2864_1_427 (nat_lit 64) (ec91734_2864_1_1033 P ec91734_2864_1_44 (ec91734_2864_1_172 P) ec91734_2864_1_390 (ec91734_2864_1_1469 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2118 P)

omit h in
theorem ec91734_2864_1_2122 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1411 P) (Nat.add ec91734_2864_1_951 ec91734_2864_1_604) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2116 P (ec91734_2864_1_1419 P ec91734_2864_1_507 Bool.true (nat_lit 3989505) (ec91734_2864_1_1422 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_134 (nat_lit 0) ec91734_2864_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1411 P)) (ec91734_2864_1_1751 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit h in
theorem ec91734_2864_1_2123 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91734_2864_1_707 P) ec91734_2864_1_319 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 824600584) ec91734_2864_1_202 (ec91734_2864_1_1261 P) (Nat.add ec91734_2864_1_702 ec91734_2864_1_764) (ec91734_2864_1_707 P) ec91734_2864_1_319 (ec91734_2864_1_253 ec91734_2864_1_89) ec91734_2864_1_397 (ec91734_2864_1_1311 P ec91734_2864_1_89 (ec91734_2864_1_707 P) (ec91734_2864_1_952 P) (ec91734_2864_1_1322 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2864_1_1318 P) ec91734_2864_1_212 ec91734_2864_1_397 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec91734_2864_1_1318 P) ec91734_2864_1_134 ec91734_2864_1_295 (nat_lit 206150144) (ec91734_2864_1_1311 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600584)) (ec91734_2864_1_1648 P)))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2120 P)

omit h in
theorem ec91734_2864_1_2124 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec91734_2864_1_1762 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_1488 P u) ec91734_2864_1_701) (Nat.add ec91734_2864_1_1030 ec91734_2864_1_993) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1947 P u (ec91734_2864_1_1992 P u)

omit h in
theorem ec91734_2864_1_2125 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1377 P) (Nat.add ec91734_2864_1_502 ec91734_2864_1_646) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1385 P ec91734_2864_1_247 (ec91734_2864_1_303 P) ec91734_2864_1_502 ec91734_2864_1_646 (ec91734_2864_1_1387 P ec91734_2864_1_134 ec91734_2864_1_423 (nat_lit 263925) (ec91734_2864_1_1378 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2704558080)) (ec91734_2864_1_1725 P))) (ec91734_2864_1_1392 P (ec91734_2864_1_172 P) ec91734_2864_1_616 (nat_lit 64) (ec91734_2864_1_1384 P ec91734_2864_1_169 (ec91734_2864_1_172 P) (ec91734_2864_1_1238 P) (ec91734_2864_1_1383 P))) (ec91734_2864_1_2121 P)

omit h in
theorem ec91734_2864_1_2126 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1069 P) (Nat.add ec91734_2864_1_310 ec91734_2864_1_283) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1081 P (ec91734_2864_1_707 P) ec91734_2864_1_319 ec91734_2864_1_310 ec91734_2864_1_283 (ec91734_2864_1_1070 P ec91734_2864_1_24 (ec91734_2864_1_707 P) ec91734_2864_1_412 (ec91734_2864_1_1071 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2864_1_1069 P) ec91734_2864_1_134 ec91734_2864_1_178 (nat_lit 206150144) (ec91734_2864_1_1070 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600580)) (ec91734_2864_1_1485 P))) (ec91734_2864_1_2123 P)

omit h in
theorem ec91734_2864_1_2127 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1377 P) (Nat.mul (Nat.succ (nat_lit 2559)) ec91734_2864_1_910) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1390 P ec91734_2864_1_910 Bool.true (nat_lit 2559) (ec91734_2864_1_2125 P)

omit h in
theorem ec91734_2864_1_2129 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1069 P) ec91734_2864_1_463 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1069 P) (Nat.add ec91734_2864_1_652 ec91734_2864_1_463) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1069 P) ec91734_2864_1_652 ec91734_2864_1_463 Bool.true Bool.true (ec91734_2864_1_2126 P)

omit h in
theorem ec91734_2864_1_2130 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_1289 ec91734_2864_1_1503) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1865 P u (ec91734_2864_1_2035 P u)

omit h in
theorem ec91734_2864_1_2131 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1377 P) ec91734_2864_1_1366 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1377 P) (Nat.add ec91734_2864_1_953 ec91734_2864_1_1366) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1393 P ec91734_2864_1_953 ec91734_2864_1_1366 Bool.true Bool.true (ec91734_2864_1_2127 P)

omit h in
theorem ec91734_2864_1_2132 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1600 P u) (Nat.add ec91734_2864_1_580 ec91734_2864_1_1077) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2081 P u (ec91734_2864_1_1601 P u ec91734_2864_1_407 ec91734_2864_1_925 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_1600 P u) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_170 P u) (nat_lit 0) ec91734_2864_1_315 (ec91734_2864_1_1603 P u) (ec91734_2864_1_1598 P u (nat_lit 1) (ec91734_2864_1_170 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_2864_1_1786 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_170 P u) (ec91734_2864_1_978 P u))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec91734_2864_1_1600 P u) (ec91734_2864_1_1459 P u) (ec91734_2864_1_1464 P u) ec91734_2864_1_714 ec91734_2864_1_401 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec91734_2864_1_1600 P u) (ec91734_2864_1_1430 P u) (ec91734_2864_1_170 P u) ec91734_2864_1_514 ec91734_2864_1_334 (ec91734_2864_1_1599 P u ec91734_2864_1_85 (ec91734_2864_1_1430 P u) (ec91734_2864_1_1491 P u) (ec91734_2864_1_1597 P u)) (ec91734_2864_1_1599 P u (nat_lit 1) (ec91734_2864_1_170 P u) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec91734_2864_1_1786 P u))) (ec91734_2864_1_1598 P u ec91734_2864_1_21 (ec91734_2864_1_1464 P u) (ec91734_2864_1_474 P u) (ec91734_2864_1_1757 P u)) (ec91734_2864_1_1460 P u)))

omit h in
theorem ec91734_2864_1_2133 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1069 P) (Nat.add ec91734_2864_1_652 ec91734_2864_1_463) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2129 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2864_1_1069 P) ec91734_2864_1_316 Bool.true (nat_lit 206150143) (ec91734_2864_1_1081 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_134 (nat_lit 0) ec91734_2864_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1069 P)) (ec91734_2864_1_1073 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 824600580)) (ec91734_2864_1_1485 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit h in
theorem ec91734_2864_1_2134 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_729 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 824600580) ec91734_2864_1_87 (ec91734_2864_1_987 P) (Nat.add ec91734_2864_1_652 ec91734_2864_1_463) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_729 P) (nat_lit 0) ec91734_2864_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2864_1_1069 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2864_1_1069 P) (ec91734_2864_1_707 P) ec91734_2864_1_285 (ec91734_2864_1_1073 P ec91734_2864_1_24 (ec91734_2864_1_707 P) ec91734_2864_1_412 (ec91734_2864_1_1071 P))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2133 P)

omit h in
theorem ec91734_2864_1_2136 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec91734_2864_1_707 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec91734_2864_1_134)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec91734_2864_1_707 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec91734_2864_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_153 (ec91734_2864_1_707 P) ec91734_2864_1_134 (ec91734_2864_1_2134 P)

omit h in
theorem ec91734_2864_1_2137 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_882 (ec91734_2864_1_751 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2864_1_729 P) ec91734_2864_1_227 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2864_1_729 P) ec91734_2864_1_227) (ec91734_2864_1_751 P) ec91734_2864_1_882 (ec91734_2864_1_2136 P)

omit h in
theorem ec91734_2864_1_2138 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1080 ec91734_2864_1_1014) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1861 P u (ec91734_2864_1_2057 P u)

omit h in
theorem ec91734_2864_1_2139 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT (ec91734_2864_1_684 P u) (ec91734_2864_1_1507 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_897 ec91734_2864_1_1023) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2017 P u (ec91734_2864_1_1948 P u)

omit h in
theorem ec91734_2864_1_2140 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1464 P u) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_333 (ec91734_2864_1_1593 P u) (ec91734_2864_1_602 ec91734_2864_1_1077) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_1464 P u) (nat_lit 0) ec91734_2864_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2864_1_1600 P u)) (ec91734_2864_1_1599 P u ec91734_2864_1_21 (ec91734_2864_1_1464 P u) (ec91734_2864_1_474 P u) (ec91734_2864_1_1757 P u)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2132 P u)

omit h in
theorem ec91734_2864_1_2141 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec91734_2864_1_1464 P u))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec91734_2864_1_656 P u))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec91734_2864_1_1464 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) (ec91734_2864_1_656 P u)) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_151 (ec91734_2864_1_1464 P u) (ec91734_2864_1_656 P u) (ec91734_2864_1_2140 P u)

omit h in
theorem ec91734_2864_1_2142 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2864_1_1374) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1746 P u ec91734_2864_1_1374 Bool.false (nat_lit 99) (ec91734_2864_1_2138 P u)

omit h in
theorem ec91734_2864_1_2143 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1411 P) (Nat.add ec91734_2864_1_1132 ec91734_2864_1_1123) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1418 P ec91734_2864_1_1132 ec91734_2864_1_1123 Bool.true Bool.true (ec91734_2864_1_1418 P ec91734_2864_1_638 ec91734_2864_1_919 Bool.false Bool.true (ec91734_2864_1_1419 P ec91734_2864_1_586 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_1411 P) ec91734_2864_1_249 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_497 (nat_lit 0) (ec91734_2864_1_1412 P ec91734_2864_1_38 ec91734_2864_1_249 ec91734_2864_1_454 (ec91734_2864_1_1688 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2864_1_1411 P)) ec91734_2864_1_475)) (ec91734_2864_1_1419 P ec91734_2864_1_868 Bool.true (nat_lit 8191) (ec91734_2864_1_1422 P ec91734_2864_1_710 ec91734_2864_1_245 ec91734_2864_1_635 ec91734_2864_1_541 (ec91734_2864_1_1421 P ec91734_2864_1_667 ec91734_2864_1_600 (nat_lit 10) (ec91734_2864_1_1412 P ec91734_2864_1_113 ec91734_2864_1_667 ec91734_2864_1_720 (ec91734_2864_1_1618 P))) (ec91734_2864_1_1423 P ec91734_2864_1_134 ec91734_2864_1_399 (nat_lit 7) (ec91734_2864_1_1751 P)) ec91734_2864_1_1785))) (ec91734_2864_1_2122 P)

omit h in
theorem ec91734_2864_1_2144 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) ec91734_2864_1_1359 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1395 ec91734_2864_1_1359) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1743 P u ec91734_2864_1_1395 ec91734_2864_1_1359 Bool.false Bool.false (ec91734_2864_1_2142 P u)

omit h in
theorem ec91734_2864_1_2145 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_882 (ec91734_2864_1_751 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16525320) ec91734_2864_1_328 (ec91734_2864_1_1369 P) (Nat.add ec91734_2864_1_1132 ec91734_2864_1_1123) ec91734_2864_1_882 (ec91734_2864_1_751 P) (Nat.add ec91734_2864_1_501 ec91734_2864_1_625) (ec91734_2864_1_356 ec91734_2864_1_209) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2864_1_1411 P) ec91734_2864_1_249 ec91734_2864_1_709 ec91734_2864_1_501 ec91734_2864_1_625 (ec91734_2864_1_1415 P ec91734_2864_1_38 ec91734_2864_1_249 ec91734_2864_1_454 (ec91734_2864_1_1688 P)) (ec91734_2864_1_1423 P ec91734_2864_1_667 ec91734_2864_1_577 (nat_lit 64) (ec91734_2864_1_1415 P ec91734_2864_1_113 ec91734_2864_1_667 ec91734_2864_1_720 (ec91734_2864_1_1618 P)))) (ec91734_2864_1_1412 P ec91734_2864_1_209 (ec91734_2864_1_751 P) ec91734_2864_1_1119 (ec91734_2864_1_1413 P)) (nat_lit 1279) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2143 P)

omit h in
theorem ec91734_2864_1_2146 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_684 P u) (ec91734_2864_1_174 P u) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_970 ec91734_2864_1_895) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2015 P u (ec91734_2864_1_1999 P u)

omit h in
theorem ec91734_2864_1_2147 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_970 ec91734_2864_1_895) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2146 P u (ec91734_2864_1_564 P u)

omit h in
theorem ec91734_2864_1_2148 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @Eq.{1} Real (ec91734_2864_1_1488 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_217 P) (ec91734_2864_1_1467 P u)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1032 ec91734_2864_1_1400) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1952 P u (ec91734_2864_1_2060 P u)

omit h in
theorem ec91734_2864_1_2149 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LT.lt.{0} Real Real.instLT ec91734_2864_1_708 ec91734_2864_1_221 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_984 ec91734_2864_1_899) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2003 P u (ec91734_2864_1_2022 P u)

omit h in
theorem ec91734_2864_1_2150 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_984 ec91734_2864_1_899) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2149 P u OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

omit h in
theorem ec91734_2864_1_2152 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2864_1_1287) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1768 P u ec91734_2864_1_1287 Bool.false (nat_lit 99) (ec91734_2864_1_2147 P u)

omit h in
theorem ec91734_2864_1_2154 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2864_1_1467 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_692 P u) ec91734_2864_1_712) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1075 ec91734_2864_1_1375) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1892 P u (ec91734_2864_1_2095 P u)

omit h in
theorem ec91734_2864_1_2155 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.mul (Nat.succ (nat_lit 2)) ec91734_2864_1_1299) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1768 P u ec91734_2864_1_1299 Bool.true (nat_lit 2) (ec91734_2864_1_2150 P u)

omit h in
theorem ec91734_2864_1_2157 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1368 ec91734_2864_1_1540) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1960 P u (ec91734_2864_1_2078 P u)

omit h in
theorem ec91734_2864_1_2158 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) ec91734_2864_1_1448 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1324 ec91734_2864_1_1448) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1767 P u ec91734_2864_1_1324 ec91734_2864_1_1448 Bool.true Bool.false (ec91734_2864_1_2155 P u)

omit h in
theorem ec91734_2864_1_2160 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), @LE.le.{0} Real Real.instLE (ec91734_2864_1_1507 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_1488 P u) ec91734_2864_1_701) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1022 ec91734_2864_1_1360) Bool.false :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1975 P u (ec91734_2864_1_2124 P u)

omit h in
theorem ec91734_2864_1_2161 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1465 ec91734_2864_1_1302) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1767 P u ec91734_2864_1_1465 ec91734_2864_1_1302 Bool.false Bool.false (ec91734_2864_1_1768 P u ec91734_2864_1_1462 Bool.false (nat_lit 199) (ec91734_2864_1_1774 P u (ec91734_2864_1_768 P) (ec91734_2864_1_707 P) ec91734_2864_1_1137 ec91734_2864_1_1187 (ec91734_2864_1_1764 P u ec91734_2864_1_740 (ec91734_2864_1_768 P) (ec91734_2864_1_1755 P u) (ec91734_2864_1_1812 P u)) (ec91734_2864_1_1763 P u ec91734_2864_1_779 (ec91734_2864_1_707 P) (ec91734_2864_1_1758 P u) (ec91734_2864_1_1765 P u)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec91734_2864_1_707 P)).2)) (ec91734_2864_1_2152 P u)

omit h in
theorem ec91734_2864_1_2162 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) (Nat.add ec91734_2864_1_1530 ec91734_2864_1_1626) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2103 P (ec91734_2864_1_2029 P)

omit h in
theorem ec91734_2864_1_2163 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) ec91734_2864_1_1545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1546 ec91734_2864_1_1545) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1767 P u ec91734_2864_1_1546 ec91734_2864_1_1545 Bool.false Bool.false (ec91734_2864_1_2161 P u)

omit h in
theorem ec91734_2864_1_2164 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) ec91734_2864_1_1693 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1627 P) (Nat.add ec91734_2864_1_1707 ec91734_2864_1_1693) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1633 P ec91734_2864_1_1707 ec91734_2864_1_1693 Bool.true Bool.false (ec91734_2864_1_2162 P)

omit h in
theorem ec91734_2864_1_2165 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1426 ec91734_2864_1_1382) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2034 P u (ec91734_2864_1_2113 P u)

omit h in
theorem ec91734_2864_1_2166 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1377 P) (Nat.add ec91734_2864_1_953 ec91734_2864_1_1366) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2131 P (ec91734_2864_1_2018 P)

omit h in
theorem ec91734_2864_1_2167 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_251 (ec91734_2864_1_976 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2704558080) ec91734_2864_1_302 (ec91734_2864_1_1344 P) (Nat.add ec91734_2864_1_953 ec91734_2864_1_1366) ec91734_2864_1_251 (ec91734_2864_1_976 P) (Nat.mul (nat_lit 10549251) ec91734_2864_1_396) (Nat.mul (nat_lit 2560) ec91734_2864_1_536) (ec91734_2864_1_1445 P (nat_lit 10549251) (ec91734_2864_1_1750 P)) (ec91734_2864_1_1387 P (ec91734_2864_1_946 P) ec91734_2864_1_536 (nat_lit 2560) (ec91734_2864_1_1378 P ec91734_2864_1_40 (ec91734_2864_1_946 P) ec91734_2864_1_375 (ec91734_2864_1_1685 P))) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2166 P)

omit h in
theorem ec91734_2864_1_2169 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1432 P) (Nat.add ec91734_2864_1_456 ec91734_2864_1_517) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1438 P ec91734_2864_1_251 (ec91734_2864_1_976 P) ec91734_2864_1_456 ec91734_2864_1_517 (ec91734_2864_1_1437 P ec91734_2864_1_134 ec91734_2864_1_272 (nat_lit 10549251) (ec91734_2864_1_1433 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2766093953024)) (ec91734_2864_1_1694 P))) (ec91734_2864_1_1439 P (ec91734_2864_1_946 P) ec91734_2864_1_389 (nat_lit 2560) (ec91734_2864_1_1429 P ec91734_2864_1_15 (ec91734_2864_1_946 P) ec91734_2864_1_402 (ec91734_2864_1_1620 P))) (ec91734_2864_1_2167 P)

omit h in
theorem ec91734_2864_1_2170 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1446 P) (Nat.add ec91734_2864_1_555 ec91734_2864_1_640) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1458 P ec91734_2864_1_251 (ec91734_2864_1_976 P) ec91734_2864_1_555 ec91734_2864_1_640 (ec91734_2864_1_1457 P ec91734_2864_1_134 ec91734_2864_1_448 (nat_lit 10549251) (ec91734_2864_1_1449 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 428728440)) (ec91734_2864_1_1733 P))) (ec91734_2864_1_1451 P (ec91734_2864_1_946 P) ec91734_2864_1_624 (nat_lit 2560) (ec91734_2864_1_1447 P ec91734_2864_1_181 (ec91734_2864_1_946 P) ec91734_2864_1_1117 (ec91734_2864_1_1444 P))) (ec91734_2864_1_2167 P)

omit h in
theorem ec91734_2864_1_2171 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1432 P) (Nat.mul (Nat.succ (nat_lit 65535)) ec91734_2864_1_732) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1436 P ec91734_2864_1_732 Bool.true (nat_lit 65535) (ec91734_2864_1_2169 P)

omit h in
theorem ec91734_2864_1_2172 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1446 P) (Nat.mul (Nat.succ (nat_lit 9)) ec91734_2864_1_892) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1453 P ec91734_2864_1_892 Bool.true (nat_lit 9) (ec91734_2864_1_2170 P)

omit h in
theorem ec91734_2864_1_2173 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1432 P) ec91734_2864_1_1026 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1432 P) (Nat.add ec91734_2864_1_810 ec91734_2864_1_1026) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1432 P) ec91734_2864_1_810 ec91734_2864_1_1026 Bool.true Bool.true (ec91734_2864_1_2171 P)

omit h in
theorem ec91734_2864_1_2174 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1446 P) ec91734_2864_1_603 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1446 P) (Nat.add ec91734_2864_1_943 ec91734_2864_1_603) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1456 P ec91734_2864_1_943 ec91734_2864_1_603 Bool.true Bool.true (ec91734_2864_1_2172 P)

omit h in
theorem ec91734_2864_1_2176 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1324 ec91734_2864_1_1448) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2158 P u (ec91734_2864_1_1972 P u)

omit h in
theorem ec91734_2864_1_2178 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1446 P) (Nat.add ec91734_2864_1_943 ec91734_2864_1_603) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2174 P (ec91734_2864_1_1453 P ec91734_2864_1_512 Bool.true (nat_lit 104345629) (ec91734_2864_1_1458 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_134 (nat_lit 0) ec91734_2864_1_364 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1446 P)) (ec91734_2864_1_1756 P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit h in
theorem ec91734_2864_1_2180 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1432 P) (Nat.add ec91734_2864_1_810 ec91734_2864_1_1026) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2173 P (ec91734_2864_1_1436 P ec91734_2864_1_992 Bool.true (nat_lit 2559) (ec91734_2864_1_1438 P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec91734_2864_1_946 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec91734_2864_1_940 P) ec91734_2864_1_250) ec91734_2864_1_485 ec91734_2864_1_756 (ec91734_2864_1_1437 P (ec91734_2864_1_946 P) ec91734_2864_1_374 (nat_lit 65536) (ec91734_2864_1_1433 P ec91734_2864_1_15 (ec91734_2864_1_946 P) ec91734_2864_1_402 (ec91734_2864_1_1620 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2864_1_1432 P) (ec91734_2864_1_940 P) ec91734_2864_1_250 ec91734_2864_1_481 ec91734_2864_1_430 (ec91734_2864_1_1433 P ec91734_2864_1_109 (ec91734_2864_1_916 P) (ec91734_2864_1_1120 P) (ec91734_2864_1_1431 P)) (ec91734_2864_1_1466 P (nat_lit 1048576) (ec91734_2864_1_1727 P))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec91734_2864_1_916 P)).2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 84) ec91734_2864_1_95 (ec91734_2864_1_1094 P) (Nat.add ec91734_2864_1_290 ec91734_2864_1_655) (ec91734_2864_1_916 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_154 ec91734_2864_1_27) (nat_lit 0) (ec91734_2864_1_1166 P ec91734_2864_1_27 (ec91734_2864_1_916 P) (ec91734_2864_1_353 P) (ec91734_2864_1_1153 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1151 P)) (nat_lit 19) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1151 P) ec91734_2864_1_290 ec91734_2864_1_655 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_1151 P) (ec91734_2864_1_103 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_194 (nat_lit 0) (ec91734_2864_1_1152 P (nat_lit 1) (ec91734_2864_1_103 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec91734_2864_1_1520 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2864_1_1151 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec91734_2864_1_123 (ec91734_2864_1_627 P) ec91734_2864_1_838 (ec91734_2864_1_103 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_184 (nat_lit 0) (ec91734_2864_1_1405 P) (ec91734_2864_1_760 P) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec91734_2864_1_1131 P Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_725 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (nat_lit 0) ec91734_2864_1_264 (ec91734_2864_1_760 P) (ec91734_2864_1_1242 P) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_660 P) (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters.X P) (ec91734_2864_1_66 P ec91734_2864_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 150))).1 (ec91734_2864_1_61 P))) (ec91734_2864_1_1560 P)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec91734_2864_1_1151 P) (ec91734_2864_1_944 P) (ec91734_2864_1_103 P) ec91734_2864_1_451 ec91734_2864_1_185 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec91734_2864_1_1151 P) (ec91734_2864_1_916 P) ec91734_2864_1_300 (nat_lit 20) (ec91734_2864_1_1152 P ec91734_2864_1_27 (ec91734_2864_1_916 P) (ec91734_2864_1_353 P) (ec91734_2864_1_1153 P))) (ec91734_2864_1_1166 P (nat_lit 1) (ec91734_2864_1_103 P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84)) (ec91734_2864_1_1520 P)) (ec91734_2864_1_1424 P)))))))

omit h in
theorem ec91734_2864_1_2181 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1446 P) (Nat.add ec91734_2864_1_1127 ec91734_2864_1_1128) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1456 P ec91734_2864_1_1127 ec91734_2864_1_1128 Bool.true Bool.true (ec91734_2864_1_1456 P ec91734_2864_1_636 ec91734_2864_1_912 Bool.false Bool.true (ec91734_2864_1_1453 P ec91734_2864_1_570 Bool.false (nat_lit 25599) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec91734_2864_1_1446 P) ec91734_2864_1_249 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_518 (nat_lit 0) (ec91734_2864_1_1449 P ec91734_2864_1_8 ec91734_2864_1_249 ec91734_2864_1_426 (ec91734_2864_1_1709 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2864_1_1446 P)) ec91734_2864_1_475)) (ec91734_2864_1_1453 P ec91734_2864_1_877 Bool.true (nat_lit 163839) (ec91734_2864_1_1458 P ec91734_2864_1_710 ec91734_2864_1_245 ec91734_2864_1_612 ec91734_2864_1_522 (ec91734_2864_1_1457 P ec91734_2864_1_667 ec91734_2864_1_588 (nat_lit 10) (ec91734_2864_1_1449 P ec91734_2864_1_74 ec91734_2864_1_667 ec91734_2864_1_719 (ec91734_2864_1_1643 P))) (ec91734_2864_1_1451 P ec91734_2864_1_134 ec91734_2864_1_364 (nat_lit 7) (ec91734_2864_1_1756 P)) ec91734_2864_1_1785))) (ec91734_2864_1_2178 P)

omit h in
theorem ec91734_2864_1_2182 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT (ec91734_2864_1_949 P) ec91734_2864_1_262 :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2766093953024) ec91734_2864_1_190 (ec91734_2864_1_1397 P) (Nat.add ec91734_2864_1_810 ec91734_2864_1_1026) (ec91734_2864_1_949 P) ec91734_2864_1_262 (Nat.mul (nat_lit 5) ec91734_2864_1_488) ec91734_2864_1_379 (ec91734_2864_1_1439 P (ec91734_2864_1_916 P) ec91734_2864_1_488 (nat_lit 5) (ec91734_2864_1_1429 P ec91734_2864_1_109 (ec91734_2864_1_916 P) (ec91734_2864_1_1120 P) (ec91734_2864_1_1431 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2864_1_1432 P) ec91734_2864_1_213 ec91734_2864_1_379 (ec91734_2864_1_1466 P (nat_lit 1345061248) (ec91734_2864_1_1727 P))) (nat_lit 511) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2180 P)

omit h in
theorem ec91734_2864_1_2183 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1191 P) (Nat.add ec91734_2864_1_424 ec91734_2864_1_284) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_1210 P (ec91734_2864_1_949 P) ec91734_2864_1_262 ec91734_2864_1_424 ec91734_2864_1_284 (ec91734_2864_1_1212 P (ec91734_2864_1_916 P) ec91734_2864_1_265 (nat_lit 5) (ec91734_2864_1_1172 P ec91734_2864_1_52 (ec91734_2864_1_916 P) ec91734_2864_1_418 (ec91734_2864_1_1189 P))) (ec91734_2864_1_1212 P ec91734_2864_1_134 ec91734_2864_1_208 (nat_lit 1345061248) (ec91734_2864_1_1172 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5380245012)) (ec91734_2864_1_1525 P))) (ec91734_2864_1_2182 P)

omit h in
theorem ec91734_2864_1_2184 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1191 P) ec91734_2864_1_465 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1191 P) (Nat.add ec91734_2864_1_668 ec91734_2864_1_465) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec91734_2864_1_1191 P) ec91734_2864_1_668 ec91734_2864_1_465 Bool.true Bool.true (ec91734_2864_1_2183 P)

omit h in
theorem ec91734_2864_1_2185 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1191 P) (Nat.add ec91734_2864_1_668 ec91734_2864_1_465) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2184 P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec91734_2864_1_1191 P) ec91734_2864_1_311 Bool.true (nat_lit 1345061247) (ec91734_2864_1_1210 P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec91734_2864_1_134 (nat_lit 0) ec91734_2864_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec91734_2864_1_1191 P)) (ec91734_2864_1_1179 P (nat_lit 1) ec91734_2864_1_134 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5380245012)) (ec91734_2864_1_1525 P)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit h in
theorem ec91734_2864_1_2186 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_882 (ec91734_2864_1_946 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 428728440) ec91734_2864_1_312 (ec91734_2864_1_1414 P) (Nat.add ec91734_2864_1_1127 ec91734_2864_1_1128) ec91734_2864_1_882 (ec91734_2864_1_946 P) (Nat.add ec91734_2864_1_543 ec91734_2864_1_623) (ec91734_2864_1_349 ec91734_2864_1_181) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec91734_2864_1_1446 P) ec91734_2864_1_249 ec91734_2864_1_709 ec91734_2864_1_543 ec91734_2864_1_623 (ec91734_2864_1_1447 P ec91734_2864_1_8 ec91734_2864_1_249 ec91734_2864_1_426 (ec91734_2864_1_1709 P)) (ec91734_2864_1_1451 P ec91734_2864_1_667 ec91734_2864_1_589 (nat_lit 64) (ec91734_2864_1_1447 P ec91734_2864_1_74 ec91734_2864_1_667 ec91734_2864_1_719 (ec91734_2864_1_1643 P)))) (ec91734_2864_1_1449 P ec91734_2864_1_181 (ec91734_2864_1_946 P) ec91734_2864_1_1117 (ec91734_2864_1_1444 P)) (nat_lit 25599) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2181 P)

omit h in
theorem ec91734_2864_1_2187 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_940 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 5380245012) ec91734_2864_1_100 (ec91734_2864_1_1106 P) (Nat.add ec91734_2864_1_668 ec91734_2864_1_465) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec91734_2864_1_940 P) (nat_lit 0) ec91734_2864_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec91734_2864_1_1191 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec91734_2864_1_1191 P) (ec91734_2864_1_916 P) ec91734_2864_1_306 (ec91734_2864_1_1179 P ec91734_2864_1_52 (ec91734_2864_1_916 P) ec91734_2864_1_418 (ec91734_2864_1_1189 P))) (nat_lit 4) (@Eq.refl.{1} Bool Bool.true) (ec91734_2864_1_2185 P)

omit h in
theorem ec91734_2864_1_2188 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec91734_2864_1_916 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec91734_2864_1_134)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec91734_2864_1_916 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec91734_2864_1_134) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_153 (ec91734_2864_1_916 P) ec91734_2864_1_134 (ec91734_2864_1_2187 P)

omit h in
theorem ec91734_2864_1_2189 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_882 (ec91734_2864_1_946 P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2864_1_940 P) ec91734_2864_1_227 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2864_1_940 P) ec91734_2864_1_227) (ec91734_2864_1_946 P) ec91734_2864_1_882 (ec91734_2864_1_2188 P)

omit h in
theorem ec91734_2864_1_2190 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1395 ec91734_2864_1_1359) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2144 P u (ec91734_2864_1_2111 P u)

omit h in
theorem ec91734_2864_1_2193 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2864_1_729 P) ec91734_2864_1_227 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2137 P (ec91734_2864_1_2145 P)

omit h in
theorem ec91734_2864_1_2194 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_227 (ec91734_2864_1_729 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec91734_2864_1_729 P) ec91734_2864_1_227 (ec91734_2864_1_2193 P)

omit h in
theorem ec91734_2864_1_2195 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_947 ec91734_2864_1_1541) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2055 P u (ec91734_2864_1_2176 P u)

omit h in
theorem ec91734_2864_1_2196 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) ec91734_2864_1_1681 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1573 ec91734_2864_1_1681) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1767 P u ec91734_2864_1_1573 ec91734_2864_1_1681 Bool.true Bool.false (ec91734_2864_1_2195 P u)

omit h in
theorem ec91734_2864_1_2197 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_893 ec91734_2864_1_1194) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2065 P u (ec91734_2864_1_2194 P)

omit h in
theorem ec91734_2864_1_2198 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.mul (Nat.succ (nat_lit 99)) ec91734_2864_1_1386) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1768 P u ec91734_2864_1_1386 Bool.true (nat_lit 99) (ec91734_2864_1_2197 P u)

omit h in
theorem ec91734_2864_1_2199 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1546 ec91734_2864_1_1545) (Bool.or Bool.false Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2163 P u (ec91734_2864_1_2165 P u)

omit h in
theorem ec91734_2864_1_2202 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec91734_2864_1_940 P) ec91734_2864_1_227 → False :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ ec91734_2864_1_2189 P (ec91734_2864_1_2186 P)

omit h in
theorem ec91734_2864_1_2203 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters), @LT.lt.{0} Real Real.instLT ec91734_2864_1_227 (ec91734_2864_1_940 P) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec91734_2864_1_940 P) ec91734_2864_1_227 (ec91734_2864_1_2202 P)

omit h in
theorem ec91734_2864_1_2204 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.add ec91734_2864_1_784 ec91734_2864_1_934) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1667 P u ec91734_2864_1_227 (ec91734_2864_1_940 P) ec91734_2864_1_784 ec91734_2864_1_934 (ec91734_2864_1_1671 P u ec91734_2864_1_134 ec91734_2864_1_742 (nat_lit 18446744073709551616) (ec91734_2864_1_1662 P u ec91734_2864_1_10 ec91734_2864_1_134 (ec91734_2864_1_797 P u) (ec91734_2864_1_1835 P u))) (ec91734_2864_1_1814 P u) (ec91734_2864_1_2203 P)

omit h in
theorem ec91734_2864_1_2205 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1663 P u) (Nat.mul (Nat.succ (nat_lit 399)) ec91734_2864_1_1245) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1670 P u ec91734_2864_1_1245 Bool.true (nat_lit 399) (ec91734_2864_1_2204 P u)

omit h in
theorem ec91734_2864_1_2206 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_801 ec91734_2864_1_942) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1903 P u (ec91734_2864_1_2203 P)

omit h in
theorem ec91734_2864_1_2207 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.mul (Nat.succ (nat_lit 15)) ec91734_2864_1_1247) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1704 P u ec91734_2864_1_1247 Bool.true (nat_lit 15) (ec91734_2864_1_2206 P u)

omit h in
theorem ec91734_2864_1_2208 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) ec91734_2864_1_1291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.add ec91734_2864_1_1257 ec91734_2864_1_1291) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1700 P u ec91734_2864_1_1257 ec91734_2864_1_1291 Bool.true Bool.false (ec91734_2864_1_2207 P u)

omit h in
theorem ec91734_2864_1_2210 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_822 ec91734_2864_1_1034) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2007 P u (ec91734_2864_1_2203 P)

omit h in
theorem ec91734_2864_1_2211 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.mul (Nat.succ (nat_lit 599)) ec91734_2864_1_1298) Bool.true :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1746 P u ec91734_2864_1_1298 Bool.true (nat_lit 599) (ec91734_2864_1_2210 P u)

omit h in
theorem ec91734_2864_1_2212 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) ec91734_2864_1_1537 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1325 ec91734_2864_1_1537) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1743 P u ec91734_2864_1_1325 ec91734_2864_1_1537 Bool.true Bool.false (ec91734_2864_1_2211 P u)

omit h in
theorem ec91734_2864_1_2215 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1573 ec91734_2864_1_1681) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2196 P u (ec91734_2864_1_2199 P u)

omit h in
theorem ec91734_2864_1_2216 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) ec91734_2864_1_1760 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add ec91734_2864_1_1735 ec91734_2864_1_1760) (Bool.or Bool.true Bool.true) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1767 P u ec91734_2864_1_1735 ec91734_2864_1_1760 Bool.true Bool.true (ec91734_2864_1_2215 P u)

omit h in
theorem ec91734_2864_1_2218 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1737 P u) (Nat.add ec91734_2864_1_1325 ec91734_2864_1_1537) (Bool.or Bool.true Bool.false) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2212 P u (ec91734_2864_1_2190 P u)

omit h in
theorem ec91734_2864_1_2244 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1704 P u

omit h in
theorem ec91734_2864_1_2248 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1768 P u

omit h in
theorem ec91734_2864_1_2254 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec91734_2864_1_276 (ec91734_2864_1_1649 P u)) (ec91734_2864_1_1504 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_276 ec91734_2864_1_205) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1783 P u

omit h in
theorem ec91734_2864_1_2255 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_1767 P u

omit h in
theorem ec91734_2864_1_2276 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1695 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2244 P u

omit h in
theorem ec91734_2864_1_2278 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.add k l) (Bool.or s t) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2255 P u

omit h in
theorem ec91734_2864_1_2281 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec91734_2864_1_1762 P u) (Nat.mul (Nat.succ n) k) s :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2248 P u

omit h in
theorem ec91734_2864_1_2284 :
    ∀ (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec91734_2864_1_276 (ec91734_2864_1_1649 P u)) (ec91734_2864_1_1504 P u) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec91734_2864_1_276 ec91734_2864_1_205) :=
  fun (P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters) (u : Real) ↦ ec91734_2864_1_2254 P u

end Range

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


