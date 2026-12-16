-- Prove2me | Definitions.hex_0e.hex_4b.Def_OAIQ844VE086
-- name    : OAIQ844VE086
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:22:44.125593+00:00
-- url     : https://prove2.me/theorems/0e4b5d4b-cf27-52fc-8d46-e0eb94b8a556
-- title:
--   Definitions bundle OAIQ844VE086 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 620 declarations of OpenAI's Lean: 353 definitions and 267 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1003`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1006`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1009`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1011`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1012`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1014`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1015`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1022`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1023`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1031`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1032`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1033`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1035`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1041`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1043`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1046`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1063`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1077`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1078`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1079`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1084`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1087`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1089`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1098`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1099`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1102`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1124`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1127`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1133`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1137`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1162` and 313 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_LabelBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelBounds.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean), [`Vojta_Geometry_Boundary_ChartBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Boundary/ChartBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE047`, `OAIQ844VE056`, `OAIQ844VE057` and `OAIQ844VE058` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE111`, `OAIQ844VE112`, `OAIQ844VE114`, `OAIQ844VE115`, `OAIQ844VE116`, `OAIQ844VE117`, `OAIQ844VE118`, `OAIQ844VE119`, `OAIQ844VE120`, `OAIQ844VE121`, `OAIQ844VE122` and `OAIQ844VE123`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.TransferInstance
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
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_e6.hex_56.Def_OAIQ844VE047
import Definitions.hex_4b.hex_3e.Def_OAIQ844VE056
import Definitions.hex_1c.hex_59.Def_OAIQ844VE057
import Definitions.hex_18.hex_b9.Def_OAIQ844VE058

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem log_rules (b : Bool) (x : ℝ) :
    (x ≤ 0 → 0 ≤ x → L b x = 0) ∧
    (0 ≤ x → 65536 ⋆ₗ L b x < x +ₗ (1048576 ⋆ₗ 1)) ∧
    (x ≤ 0 → 65536 ⋆ₗ L b x < (-ₗ x) +ₗ (1048576 ⋆ₗ 1)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · intro h g; simp [le_antisymm h g, L_eq]
  · simpa [RealTerm.add, RealTerm.scale] using L_bound (b := b) h
  · simpa [RealTerm.add, RealTerm.scale, RealTerm.neg, L_neg] using L_bound (b := b) (neg_nonneg.mpr h)

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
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
@[reducible] noncomputable def ec70422_1298_1_745 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_1298_1_736 n)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size bounds for the labels

Uniform polynomial bounds in the Witt length control the log sizes of
the auxiliary coordinates. The same estimate applies to the target
and to lifts at a smaller scale.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry.Jacobian
open Real (exp log)

variable {r s n : ℝ} {I : Type} [Fintype I]

namespace Frame

variable {A : Type} [Fintype A] (C : Frame I A)

variable {C}

namespace Bounds

variable (h : C.Bounds n r) {x : I → ℤ}
include h

variable [DecidableEq I]

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_602 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_574

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_616 :
    Nat :=
  ec70991_6921_1_602 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_681 :
    Nat :=
  Nat.mul (nat_lit 9223372036854775808) ec70991_6921_1_616

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_685 :
    Nat :=
  ec70991_6921_1_602 ec70991_6921_1_29

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_702 :
    Nat :=
  ec70991_6921_1_602 ec70991_6921_1_134

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_741 :
    Nat :=
  ec70991_6921_1_602 ec70991_6921_1_182

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_762 :
    Nat :=
  Nat.mul (nat_lit 4) ec70991_6921_1_702

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_792 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_780 I A C) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_780 I A C) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70991_6921_1_780 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_800 :
    Nat :=
  Nat.mul (nat_lit 4) ec70991_6921_1_741

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_803 :
    Nat :=
  ec70991_6921_1_602 ec70991_6921_1_353

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_831 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_770 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_770 I A C) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_6921_1_770 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_6921_1_770 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_770 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_770 I A C) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_770 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_770 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_770 I A C) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_770 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_770 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_770 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_770 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))))))))))))) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec70991_6921_1_770 I A C) r

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_835 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_771 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_771 I A C) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_6921_1_771 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_6921_1_771 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_771 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_771 I A C) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_771 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_6921_1_771 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_771 I A C) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_771 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_771 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_771 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))))))))))))) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec70991_6921_1_771 I A C) r

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_840 :
    Nat :=
  ec70991_6921_1_602 ec70991_6921_1_380

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_860 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_854

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_861 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (f : Nat → Prop), @Eq.{1} Nat (ec70991_6921_1_103 I A C) (ec70991_6921_1_708 I A C) → @Eq.{1} Prop (f (ec70991_6921_1_103 I A C)) (f (ec70991_6921_1_708 I A C)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @ec70991_6921_1_82 (ec70991_6921_1_103 I A C) (ec70991_6921_1_708 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_863 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_852

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_864 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_829

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_867 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_852

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_871 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_829

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_873 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_854

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_875 :
    Nat :=
  ec70991_6921_1_602 ec70991_6921_1_522

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_878 :
    Nat :=
  ec70991_6921_1_864 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_880 :
    Nat :=
  ec70991_6921_1_867 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_882 :
    Nat :=
  ec70991_6921_1_863 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_885 :
    Nat :=
  ec70991_6921_1_873 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_893 :
    Nat :=
  ec70991_6921_1_871 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_895 :
    Nat :=
  ec70991_6921_1_860 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_906 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_6921_1_893

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_907 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_882

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_909 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_6921_1_885

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_911 :
    Nat :=
  ec70991_6921_1_867 ec70991_6921_1_40

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_916 :
    Nat :=
  ec70991_6921_1_864 ec70991_6921_1_16

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_918 :
    Nat :=
  ec70991_6921_1_863 ec70991_6921_1_40

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_922 :
    Nat :=
  ec70991_6921_1_860 ec70991_6921_1_59

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_923 :
    Nat :=
  ec70991_6921_1_873 ec70991_6921_1_59

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_929 :
    Nat :=
  ec70991_6921_1_871 ec70991_6921_1_16

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_948 :
    Nat :=
  ec70991_6921_1_864 ec70991_6921_1_106

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_950 :
    Nat :=
  ec70991_6921_1_860 ec70991_6921_1_122

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_953 :
    Nat :=
  ec70991_6921_1_867 ec70991_6921_1_132

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_954 :
    Nat :=
  ec70991_6921_1_863 ec70991_6921_1_132

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_956 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_923

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_958 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_6921_1_918

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_960 :
    Nat :=
  ec70991_6921_1_873 ec70991_6921_1_122

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_965 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_929

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_967 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (b : Real), (@LE.le.{0} Real Real.instLE (ec70991_6921_1_944 r I A C) b → False) → @LT.lt.{0} Real Real.instLT b (ec70991_6921_1_944 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec70991_6921_1_944 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_973 :
    Nat :=
  ec70991_6921_1_871 ec70991_6921_1_106

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_976 :
    Nat :=
  ec70991_6921_1_67 ec70991_6921_1_907

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_990 :
    Nat :=
  ec70991_6921_1_863 ec70991_6921_1_204

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_992 :
    Nat :=
  ec70991_6921_1_871 ec70991_6921_1_218

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_996 :
    Nat :=
  ec70991_6921_1_860 ec70991_6921_1_224

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1003 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_6921_1_948

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1006 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_6921_1_973

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1009 :
    Nat :=
  ec70991_6921_1_867 ec70991_6921_1_204

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1011 :
    Nat :=
  ec70991_6921_1_873 ec70991_6921_1_224

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1012 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_954

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1014 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_6921_1_960

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1015 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_6921_1_950

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1022 :
    Nat :=
  ec70991_6921_1_64 ec70991_6921_1_965

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1023 :
    Nat :=
  ec70991_6921_1_75 ec70991_6921_1_956

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1031 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_6921_1_990

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1032 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_6921_1_1009

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1033 :
    Nat :=
  ec70991_6921_1_873 ec70991_6921_1_275

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1035 :
    Nat :=
  ec70991_6921_1_871 ec70991_6921_1_274

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1041 :
    Nat :=
  ec70991_6921_1_863 ec70991_6921_1_335

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1043 :
    Nat :=
  ec70991_6921_1_864 ec70991_6921_1_274

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1046 :
    Nat :=
  ec70991_6921_1_860 ec70991_6921_1_275

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1058 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_219 ec70991_6921_1_889 ec70991_6921_1_219 ec70991_6921_1_889 :=
  ec70991_6921_1_355 ec70991_6921_1_889

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1061 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_219 ec70991_6921_1_889 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_219 ec70991_6921_1_889 d t :=
  ec70991_6921_1_299 ec70991_6921_1_889

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1063 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_1012

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1065 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_219 ec70991_6921_1_889 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_6921_1_219 ec70991_6921_1_889) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_219 d) :=
  ec70991_6921_1_316 ec70991_6921_1_889

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1066 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (y : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70991_6921_1_944 r I A C)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70991_6921_1_944 r I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec70991_6921_1_944 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 2) y) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_166 (ec70991_6921_1_944 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1068 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_219 ec70991_6921_1_889 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_6921_1_219 ec70991_6921_1_889) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_219 d) :=
  ec70991_6921_1_309 ec70991_6921_1_889

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1074 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1067 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1067 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1067 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70991_6921_1_1067

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1077 :
    Nat :=
  ec70991_6921_1_867 ec70991_6921_1_401

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1078 :
    Nat :=
  ec70991_6921_1_864 ec70991_6921_1_387

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1079 :
    Nat :=
  ec70991_6921_1_871 ec70991_6921_1_387

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1081 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1067 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70991_6921_1_1067

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1084 :
    Nat :=
  ec70991_6921_1_863 ec70991_6921_1_401

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1087 :
    Nat :=
  ec70991_6921_1_860 ec70991_6921_1_420

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1089 :
    Nat :=
  ec70991_6921_1_873 ec70991_6921_1_420

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1098 :
    Nat :=
  ec70991_6921_1_863 ec70991_6921_1_503

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1099 :
    Nat :=
  ec70991_6921_1_873 ec70991_6921_1_531

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1100 :
    Nat :=
  ec70991_6921_1_864 ec70991_6921_1_495

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1102 :
    Nat :=
  ec70991_6921_1_867 ec70991_6921_1_503

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1105 :
    Nat :=
  ec70991_6921_1_871 ec70991_6921_1_495

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1107 :
    Nat :=
  ec70991_6921_1_860 ec70991_6921_1_531

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1110 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70991_6921_1_140 ec70991_6921_1_1013 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70991_6921_1_140 ec70991_6921_1_1013) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_140 d) :=
  ec70991_6921_1_196 ec70991_6921_1_1013

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1112 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70991_6921_1_140 ec70991_6921_1_1013 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70991_6921_1_140 ec70991_6921_1_1013) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_140 d) :=
  ec70991_6921_1_195 ec70991_6921_1_1013

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1115 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70991_6921_1_140 ec70991_6921_1_1013 ec70991_6921_1_140 ec70991_6921_1_1013 :=
  ec70991_6921_1_188 ec70991_6921_1_1013

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1124 :
    Nat :=
  Nat.mul (nat_lit 10) ec70991_6921_1_1105

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1125 :
    Nat :=
  ec70991_6921_1_863 ec70991_6921_1_568

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1126 :
    Nat :=
  ec70991_6921_1_860 ec70991_6921_1_567

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1127 :
    Nat :=
  ec70991_6921_1_873 ec70991_6921_1_567

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1128 :
    Nat :=
  ec70991_6921_1_864 ec70991_6921_1_599

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1131 :
    Nat :=
  ec70991_6921_1_867 ec70991_6921_1_568

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1133 :
    Nat :=
  ec70991_6921_1_871 ec70991_6921_1_599

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1135 :
    Nat :=
  Nat.mul (nat_lit 19) ec70991_6921_1_1107

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1137 :
    Nat :=
  Nat.mul (nat_lit 12) ec70991_6921_1_1099

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1138 :
    Nat :=
  Nat.mul (nat_lit 19) ec70991_6921_1_1100

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1162 :
    Nat :=
  ec70991_6921_1_863 ec70991_6921_1_611

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1163 :
    Nat :=
  ec70991_6921_1_867 ec70991_6921_1_611

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1165 :
    Nat :=
  ec70991_6921_1_871 ec70991_6921_1_625

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1166 :
    Nat :=
  ec70991_6921_1_864 ec70991_6921_1_625

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1171 :
    Nat :=
  Nat.mul (nat_lit 19) ec70991_6921_1_1131

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1173 :
    Nat :=
  ec70991_6921_1_873 ec70991_6921_1_626

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1174 :
    Nat :=
  ec70991_6921_1_860 ec70991_6921_1_626

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1179 :
    Nat :=
  ec70991_6921_1_864 ec70991_6921_1_668

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1187 :
    Nat :=
  ec70991_6921_1_867 ec70991_6921_1_679

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1191 :
    Nat :=
  ec70991_6921_1_871 ec70991_6921_1_668

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1197 :
    Nat :=
  ec70991_6921_1_863 ec70991_6921_1_679

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1201 :
    Nat :=
  ec70991_6921_1_873 ec70991_6921_1_662

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1202 :
    Nat :=
  ec70991_6921_1_860 ec70991_6921_1_662

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1205 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1183

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1213 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1183

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1221 :
    Nat :=
  ec70991_6921_1_871 ec70991_6921_1_706

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1222 :
    Nat :=
  ec70991_6921_1_863 ec70991_6921_1_705

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1224 :
    Nat :=
  ec70991_6921_1_864 ec70991_6921_1_706

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1225 :
    Nat :=
  ec70991_6921_1_867 ec70991_6921_1_705

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1230 :
    Nat :=
  ec70991_6921_1_1213 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1237 :
    Nat :=
  ec70991_6921_1_860 ec70991_6921_1_704

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1241 :
    Nat :=
  ec70991_6921_1_873 ec70991_6921_1_704

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1243 :
    Nat :=
  ec70991_6921_1_1205 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1257 :
    Nat :=
  ec70991_6921_1_864 ec70991_6921_1_753

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1260 :
    Nat :=
  ec70991_6921_1_873 ec70991_6921_1_743

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1261 :
    Nat :=
  ec70991_6921_1_860 ec70991_6921_1_743

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1264 :
    Nat :=
  ec70991_6921_1_867 ec70991_6921_1_764

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1265 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_86

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1266 :
    Nat :=
  ec70991_6921_1_863 ec70991_6921_1_764

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1268 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_1243

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1270 :
    Nat :=
  ec70991_6921_1_871 ec70991_6921_1_753

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1275 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_86

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1287 :
    Nat :=
  ec70991_6921_1_860 ec70991_6921_1_784

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1290 :
    Nat :=
  ec70991_6921_1_873 ec70991_6921_1_784

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1293 :
    Nat :=
  ec70991_6921_1_867 ec70991_6921_1_813

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1296 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_108

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1297 :
    Nat :=
  ec70991_6921_1_863 ec70991_6921_1_813

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1300 :
    Nat :=
  ec70991_6921_1_871 ec70991_6921_1_799

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1302 :
    Nat :=
  ec70991_6921_1_864 ec70991_6921_1_799

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1304 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_1275

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1305 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_108

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1312 :
    Nat :=
  ec70991_6921_1_50 ec70991_6921_1_1268

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1321 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1142 d t :=
  ec70991_6921_1_378 ec70991_6921_1_1142

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1327 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1142) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_296 d) :=
  ec70991_6921_1_452 ec70991_6921_1_1142

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1328 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1142) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_296 d) :=
  ec70991_6921_1_389 ec70991_6921_1_1142

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1329 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_183

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1331 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_6921_1_1302

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1334 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1142 ec70991_6921_1_296 ec70991_6921_1_1142 :=
  ec70991_6921_1_414 ec70991_6921_1_1142

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1336 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_6921_1_1293

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1337 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_6921_1_1287

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1343 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_183

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1348 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1318 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1318 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70991_6921_1_1318

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1349 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1318 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1318 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1318 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70991_6921_1_1318

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1354 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1304

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1356 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1318 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1318 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70991_6921_1_1318

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1358 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1318 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1318 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1318 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70991_6921_1_1318

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1362 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1318 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1318 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70991_6921_1_1318

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1366 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_6921_1_1343

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1367 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_301

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1368 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1210 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1210) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_203 d) :=
  ec70991_6921_1_331 ec70991_6921_1_1210

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1374 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1210 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1210) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_203 d) :=
  ec70991_6921_1_330 ec70991_6921_1_1210

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1378 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1210 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1210 d t :=
  ec70991_6921_1_293 ec70991_6921_1_1210

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1386 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1210 ec70991_6921_1_203 ec70991_6921_1_1210 :=
  ec70991_6921_1_291 ec70991_6921_1_1210

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1392 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_301

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1407 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1375 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1375 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec70991_6921_1_1375 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec70991_6921_1_1375

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1409 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1375 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1375 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec70991_6921_1_1375

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1411 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1375 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec70991_6921_1_1375 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70991_6921_1_1375

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1420 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_430

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1429 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_430

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1448 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_6921_1_1420

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1451 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_543

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1457 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_543

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1468 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_570

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1475 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_570

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1479 :
    Nat :=
  Nat.add ec70991_6921_1_922 ec70991_6921_1_960

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1480 :
    Nat :=
  Nat.add ec70991_6921_1_916 ec70991_6921_1_973

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1483 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_621

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1484 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_621

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1488 :
    Nat :=
  Nat.add ec70991_6921_1_880 ec70991_6921_1_990

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1494 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_673

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1497 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42540) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42540) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42540) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42540) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42540) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 42540) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1498 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_673

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1501 :
    Nat :=
  Nat.add ec70991_6921_1_1003 ec70991_6921_1_906

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1502 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42540) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 42540) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1505 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42540) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42540) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42540) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42540) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42540) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_194 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 42540) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1506 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42540) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42540) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42540) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42540) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42540) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_194 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 42540) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1512 :
    Nat :=
  Nat.add ec70991_6921_1_1015 ec70991_6921_1_909

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1515 :
    Nat :=
  ec70991_6921_1_67 ec70991_6921_1_1488

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1517 :
    Nat :=
  ec70991_6921_1_75 ec70991_6921_1_1479

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1518 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1514 I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1514 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_1514 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1519 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1514 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1514 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_1514 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1521 :
    Nat :=
  ec70991_6921_1_64 ec70991_6921_1_1480

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1523 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1514 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1514 I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_1514 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1529 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_701

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1531 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_701

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1533 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6)) ec70991_6921_1_1512

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1534 :
    Nat :=
  ec70991_6921_1_54 ec70991_6921_1_1501

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1535 :
    Nat :=
  Nat.add ec70991_6921_1_1032 ec70991_6921_1_958

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1537 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_757

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1543 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_757

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1559 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_795

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1560 :
    Nat :=
  Nat.add ec70991_6921_1_976 ec70991_6921_1_1063

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1565 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_795

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1566 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_6921_1_1543

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1567 :
    Nat :=
  ec70991_6921_1_54 ec70991_6921_1_1535

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1569 :
    Nat :=
  Nat.add ec70991_6921_1_953 ec70991_6921_1_1098

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1570 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_845

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1576 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_845

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1581 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_881

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1588 :
    Nat :=
  Nat.add ec70991_6921_1_1046 ec70991_6921_1_1087

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1592 :
    Nat :=
  Nat.add ec70991_6921_1_1043 ec70991_6921_1_1078

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1595 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_881

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1598 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_1569

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1601 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_912

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1602 :
    Nat :=
  Nat.add ec70991_6921_1_1127 ec70991_6921_1_1014

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1603 :
    Nat :=
  Nat.mul (nat_lit 4) ec70991_6921_1_1581

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1604 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_912

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1610 :
    Nat :=
  Nat.mul (nat_lit 3) ec70991_6921_1_1595

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1611 :
    Nat :=
  Nat.mul (nat_lit 12) ec70991_6921_1_1595

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1621 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_952

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1622 :
    Nat :=
  Nat.add ec70991_6921_1_1077 ec70991_6921_1_1102

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1625 :
    Nat :=
  Nat.add ec70991_6921_1_1138 ec70991_6921_1_1035

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1626 :
    Nat :=
  Nat.add ec70991_6921_1_1135 ec70991_6921_1_1033

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1629 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_952

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1648 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_997

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1650 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_997

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1660 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1625

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1661 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1626

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1663 :
    Nat :=
  Nat.add ec70991_6921_1_1331 ec70991_6921_1_878

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1664 :
    Nat :=
  Nat.add ec70991_6921_1_1173 ec70991_6921_1_1089

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1666 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_1039

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1669 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_1039

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1672 :
    Nat :=
  Nat.add ec70991_6921_1_1171 ec70991_6921_1_1084

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1674 :
    Nat :=
  Nat.add ec70991_6921_1_1165 ec70991_6921_1_1079

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1677 :
    Nat :=
  Nat.add ec70991_6921_1_1337 ec70991_6921_1_895

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1685 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_1093

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1689 :
    Nat :=
  Nat.add ec70991_6921_1_950 ec70991_6921_1_1290

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1692 :
    Nat :=
  Nat.add ec70991_6921_1_948 ec70991_6921_1_1300

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1693 :
    Nat :=
  Nat.add ec70991_6921_1_1336 ec70991_6921_1_911

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1697 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_1093

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1702 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_1672

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1706 :
    Nat :=
  Nat.add ec70991_6921_1_1174 ec70991_6921_1_1137

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1711 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_1097

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1712 :
    Nat :=
  Nat.add ec70991_6921_1_1166 ec70991_6921_1_1124

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1713 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_1097

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1716 :
    Nat :=
  Nat.add ec70991_6921_1_1009 ec70991_6921_1_1297

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1720 :
    Nat :=
  ec70991_6921_1_31 ec70991_6921_1_1689

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1721 :
    Nat :=
  ec70991_6921_1_11 ec70991_6921_1_1692

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1723 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_1139

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1724 :
    Nat :=
  Nat.add ec70991_6921_1_1237 ec70991_6921_1_1099

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1727 :
    Nat :=
  Nat.add ec70991_6921_1_1187 ec70991_6921_1_1125

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1729 :
    Nat :=
  Nat.add ec70991_6921_1_1224 ec70991_6921_1_1105

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1731 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_1139

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1732 :
    Nat :=
  ec70991_6921_1_11 ec70991_6921_1_1716

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1733 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1706

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1734 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1712

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1737 :
    Nat :=
  ec70991_6921_1_1205 ec70991_6921_1_1164

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1740 :
    Nat :=
  Nat.add ec70991_6921_1_1163 ec70991_6921_1_1197

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1741 :
    Nat :=
  ec70991_6921_1_1213 ec70991_6921_1_1164

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1743 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2431)) ec70991_6921_1_1727

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1744 :
    Nat :=
  ec70991_6921_1_31 ec70991_6921_1_1724

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1745 :
    Nat :=
  ec70991_6921_1_11 ec70991_6921_1_1729

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1754 :
    Nat :=
  ec70991_6921_1_11 ec70991_6921_1_1740

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1756 :
    Nat :=
  Nat.add ec70991_6921_1_1264 ec70991_6921_1_1162

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1759 :
    Nat :=
  Nat.add ec70991_6921_1_1202 ec70991_6921_1_1241

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1760 :
    Nat :=
  Nat.add ec70991_6921_1_1179 ec70991_6921_1_1221

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1761 :
    Nat :=
  Nat.add ec70991_6921_1_1225 ec70991_6921_1_1197

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1769 :
    Nat :=
  Nat.add ec70991_6921_1_1257 ec70991_6921_1_1191

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1770 :
    Nat :=
  Nat.add ec70991_6921_1_1261 ec70991_6921_1_1201

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1774 :
    Nat :=
  ec70991_6921_1_11 ec70991_6921_1_1756

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1775 :
    Nat :=
  ec70991_6921_1_11 ec70991_6921_1_1760

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1776 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_1761

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1778 :
    Nat :=
  ec70991_6921_1_31 ec70991_6921_1_1759

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1782 :
    Nat :=
  ec70991_6921_1_11 ec70991_6921_1_1769

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1784 :
    Nat :=
  ec70991_6921_1_31 ec70991_6921_1_1770

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1790 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_219 ec70991_6921_1_889 ec70991_6921_1_153 ec70991_6921_1_652 :=
  ec70991_6921_1_1061 ec70991_6921_1_153 ec70991_6921_1_98 ec70991_6921_1_652 ec70991_6921_1_1058

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1795 :
    Nat :=
  Nat.add ec70991_6921_1_1023 ec70991_6921_1_1517

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1796 :
    Nat :=
  Nat.add ec70991_6921_1_1022 ec70991_6921_1_1521

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1798 :
    Nat :=
  Nat.add ec70991_6921_1_1230 ec70991_6921_1_1329

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1799 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33836) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_298 d) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1801 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1802 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33836) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C) d t :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1803 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65580) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65580) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65580) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_340 d) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1809 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65580) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65580) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65580) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_340 d) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1810 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65580) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65580) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65580) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C) d t :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1812 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33836) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33836) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33836) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_298 d) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1816 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1821 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1811 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1811 r I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1811 r I A C) (Nat.add k l) Bool.false :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_1811 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1822 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1805 r I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1805 r I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1805 r I A C) (Nat.add k l) (Bool.or s t) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_1805 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1824 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1805 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1805 r I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1805 r I A C) (Nat.add k l) Bool.false :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_1805 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1825 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1805 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1805 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_1805 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1826 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1805 r I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1805 r I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_1805 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1827 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1811 r I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1811 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_1811 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1833 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1805 r I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_1805 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_1805 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1834 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1811 r I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1811 r I A C) (Nat.mul (Nat.succ n) k) s :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_1811 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1836 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1811 r I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1811 r I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_1811 r I A C) (Nat.add k l) (Bool.or s t) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_1811 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1839 :
    Nat :=
  ec70991_6921_1_50 ec70991_6921_1_1798

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1850 :
    Nat :=
  Nat.add ec70991_6921_1_1588 ec70991_6921_1_1011

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1851 :
    Nat :=
  Nat.add ec70991_6921_1_1592 ec70991_6921_1_992

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1855 :
    Nat :=
  Nat.add ec70991_6921_1_996 ec70991_6921_1_1602

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1857 :
    Nat :=
  Nat.add ec70991_6921_1_1343 ec70991_6921_1_1429

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1859 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1851

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1860 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1850

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1864 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70991_6921_1_140 ec70991_6921_1_1013 ec70991_6921_1_51 ec70991_6921_1_325 :=
  ec70991_6921_1_198 ec70991_6921_1_1013 ec70991_6921_1_51 ec70991_6921_1_699 ec70991_6921_1_325 ec70991_6921_1_1115

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1868 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1855

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1869 :
    Nat :=
  ec70991_6921_1_57 ec70991_6921_1_1857

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1871 :
    Nat :=
  Nat.add ec70991_6921_1_1265 ec70991_6921_1_1494

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1872 :
    Nat :=
  Nat.add ec70991_6921_1_1622 ec70991_6921_1_1041

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1882 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_1872

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1884 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1871

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1895 :
    Nat :=
  Nat.add ec70991_6921_1_1451 ec70991_6921_1_1475

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1905 :
    Nat :=
  Nat.add ec70991_6921_1_1305 ec70991_6921_1_1565

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1909 :
    Nat :=
  ec70991_6921_1_57 ec70991_6921_1_1895

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1910 :
    Nat :=
  Nat.add ec70991_6921_1_1128 ec70991_6921_1_1674

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1912 :
    Nat :=
  Nat.add ec70991_6921_1_1126 ec70991_6921_1_1664

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1917 :
    Nat :=
  Nat.add ec70991_6921_1_1366 ec70991_6921_1_1566

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1919 :
    Nat :=
  Nat.add ec70991_6921_1_1531 ec70991_6921_1_1457

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1920 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1912

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1921 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1910

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1923 :
    Nat :=
  Nat.add ec70991_6921_1_1611 ec70991_6921_1_1296

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1924 :
    Nat :=
  Nat.add ec70991_6921_1_1448 ec70991_6921_1_1537

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1928 :
    Nat :=
  ec70991_6921_1_8 ec70991_6921_1_1917

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1930 :
    Nat :=
  ec70991_6921_1_57 ec70991_6921_1_1919

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1933 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1923

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1936 :
    Nat :=
  Nat.add ec70991_6921_1_1677 ec70991_6921_1_1260

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1939 :
    Nat :=
  Nat.add ec70991_6921_1_1663 ec70991_6921_1_1270

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1944 :
    Nat :=
  Nat.add ec70991_6921_1_1693 ec70991_6921_1_1266

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1946 :
    Nat :=
  ec70991_6921_1_31 ec70991_6921_1_1936

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1947 :
    Nat :=
  ec70991_6921_1_11 ec70991_6921_1_1939

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1949 :
    Nat :=
  Nat.add ec70991_6921_1_1468 ec70991_6921_1_1581

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1954 :
    Nat :=
  ec70991_6921_1_11 ec70991_6921_1_1944

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1957 :
    Nat :=
  Nat.add ec70991_6921_1_1498 ec70991_6921_1_1570

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1962 :
    Nat :=
  ec70991_6921_1_57 ec70991_6921_1_1949

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1969 :
    Nat :=
  Nat.add ec70991_6921_1_1697 ec70991_6921_1_1367

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1973 :
    Nat :=
  Nat.add ec70991_6921_1_1621 ec70991_6921_1_1483

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1974 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1969

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1977 :
    Nat :=
  Nat.add ec70991_6921_1_1731 ec70991_6921_1_1392

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1985 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1142 ec70991_6921_1_200 ec70991_6921_1_910 :=
  ec70991_6921_1_1321 ec70991_6921_1_200 ec70991_6921_1_98 ec70991_6921_1_910 ec70991_6921_1_1334

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1986 :
    Nat :=
  Nat.add ec70991_6921_1_1598 ec70991_6921_1_1560

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1992 :
    Nat :=
  Nat.add ec70991_6921_1_1711 ec70991_6921_1_1484

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1998 :
    Nat :=
  Nat.add ec70991_6921_1_1610 ec70991_6921_1_1576

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2003 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_219 ec70991_6921_1_889 ec70991_6921_1_10 ec70991_6921_1_282 :=
  ec70991_6921_1_1061 ec70991_6921_1_10 ec70991_6921_1_91 ec70991_6921_1_282 ec70991_6921_1_1790

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2007 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1998

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2009 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_1992

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2016 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1210 ec70991_6921_1_112 ec70991_6921_1_693 :=
  ec70991_6921_1_1378 ec70991_6921_1_112 ec70991_6921_1_699 ec70991_6921_1_693 ec70991_6921_1_1386

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2030 :
    Nat :=
  Nat.add ec70991_6921_1_1629 ec70991_6921_1_1648

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2031 :
    Nat :=
  Nat.add ec70991_6921_1_1669 ec70991_6921_1_1601

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2035 :
    Nat :=
  Nat.add ec70991_6921_1_1732 ec70991_6921_1_1567

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2037 :
    Nat :=
  Nat.add ec70991_6921_1_1737 ec70991_6921_1_1559

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2039 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2031

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2049 :
    Nat :=
  Nat.add ec70991_6921_1_1741 ec70991_6921_1_1603

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2053 :
    Nat :=
  Nat.add ec70991_6921_1_1533 ec70991_6921_1_1795

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2054 :
    Nat :=
  Nat.add ec70991_6921_1_1534 ec70991_6921_1_1796

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2055 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2049

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2056 :
    Nat :=
  Nat.add ec70991_6921_1_1884 ec70991_6921_1_1312

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2068 :
    Nat :=
  Nat.add ec70991_6921_1_1702 ec70991_6921_1_1774

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2070 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42540) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C) ec70991_6921_1_137 (ec70991_6921_1_806 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1497 I A C ec70991_6921_1_137 (ec70991_6921_1_816 I A C) (ec70991_6921_1_806 I A C) (ec70991_6921_1_1502 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2072 :
    Nat :=
  Nat.add ec70991_6921_1_1720 ec70991_6921_1_1778

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2073 :
    Nat :=
  Nat.add ec70991_6921_1_1754 ec70991_6921_1_1743

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2074 :
    Nat :=
  Nat.add ec70991_6921_1_1721 ec70991_6921_1_1775

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2077 :
    Nat :=
  Nat.add ec70991_6921_1_1733 ec70991_6921_1_1784

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2078 :
    Nat :=
  Nat.add ec70991_6921_1_1734 ec70991_6921_1_1782

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2087 :
    Nat :=
  Nat.add ec70991_6921_1_1924 ec70991_6921_1_1529

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2088 :
    Nat :=
  ec70991_6921_1_57 ec70991_6921_1_2087

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2089 :
    Nat :=
  Nat.add ec70991_6921_1_1744 ec70991_6921_1_1860

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2102 :
    Nat :=
  Nat.add ec70991_6921_1_1905 ec70991_6921_1_1723

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2108 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2102

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2110 :
    Nat :=
  Nat.add ec70991_6921_1_1882 ec70991_6921_1_1776

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2118 :
    Nat :=
  Nat.add ec70991_6921_1_1957 ec70991_6921_1_1713

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2124 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 ec70991_6921_1_1210 ec70991_6921_1_74 ec70991_6921_1_313 :=
  ec70991_6921_1_1378 ec70991_6921_1_74 ec70991_6921_1_155 ec70991_6921_1_313 ec70991_6921_1_2016

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2125 :
    Nat :=
  Nat.add ec70991_6921_1_1977 ec70991_6921_1_1666

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2127 :
    Nat :=
  Nat.add ec70991_6921_1_1973 ec70991_6921_1_1685

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2129 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2118

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2132 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1142 ec70991_6921_1_109 ec70991_6921_1_696 :=
  ec70991_6921_1_1321 ec70991_6921_1_109 ec70991_6921_1_91 ec70991_6921_1_696 ec70991_6921_1_1985

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2137 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2125

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2138 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2127

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2145 :
    Nat :=
  Nat.add ec70991_6921_1_1604 ec70991_6921_1_2030

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2151 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2145

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2157 :
    Nat :=
  Nat.add ec70991_6921_1_1859 ec70991_6921_1_1921

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2158 :
    Nat :=
  Nat.add ec70991_6921_1_1920 ec70991_6921_1_1868

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2159 :
    Nat :=
  Nat.add ec70991_6921_1_1650 ec70991_6921_1_2037

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2166 :
    Nat :=
  Nat.add ec70991_6921_1_1869 ec70991_6921_1_1930

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2167 :
    Nat :=
  ec70991_6921_1_61 ec70991_6921_1_2159

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2173 :
    Nat :=
  Nat.add ec70991_6921_1_1515 ec70991_6921_1_2068

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2187 :
    Nat :=
  Nat.add ec70991_6921_1_1661 ec70991_6921_1_2077

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2189 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42540) ec70991_6921_1_194 (ec70991_6921_1_1393 I A C) ec70991_6921_1_66 ec70991_6921_1_444 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1497 I A C ec70991_6921_1_66 (ec70991_6921_1_270 I A C) ec70991_6921_1_444 (ec70991_6921_1_2070 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2190 :
    Nat :=
  Nat.add ec70991_6921_1_1660 ec70991_6921_1_2078

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2193 :
    Nat :=
  Nat.add ec70991_6921_1_1839 ec70991_6921_1_2055

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2216 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C) ec70991_6921_1_222 (ec70991_6921_1_1646 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1802 r I A C ec70991_6921_1_222 (ec70991_6921_1_24 r) (ec70991_6921_1_1646 r I A C) (ec70991_6921_1_1801 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2217 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C) ec70991_6921_1_223 ec70991_6921_1_1285 :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1810 r I A C ec70991_6921_1_223 (ec70991_6921_1_979 r I A C) ec70991_6921_1_1285 (ec70991_6921_1_1816 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2220 :
    Nat :=
  Nat.add ec70991_6921_1_2007 ec70991_6921_1_1974

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1142) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_155) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_296 ec70991_6921_1_23) :=
  ec70991_6921_1_1327 ec70991_6921_1_23 ec70991_6921_1_155 ec70991_6921_1_286 ec70991_6921_1_2132

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2223 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 ec70991_6921_1_1142 ec70991_6921_1_23 ec70991_6921_1_286 :=
  ec70991_6921_1_1321 ec70991_6921_1_23 ec70991_6921_1_155 ec70991_6921_1_286 ec70991_6921_1_2132

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2224 :
    Nat :=
  Nat.add ec70991_6921_1_1954 ec70991_6921_1_2035

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2237 :
    Nat :=
  Nat.add ec70991_6921_1_1946 ec70991_6921_1_2072

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2238 :
    Nat :=
  Nat.add ec70991_6921_1_1947 ec70991_6921_1_2074

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2243 :
    Nat :=
  Nat.add ec70991_6921_1_2088 ec70991_6921_1_1928

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2244 :
    Nat :=
  Nat.add ec70991_6921_1_1354 ec70991_6921_1_2193

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2245 :
    Nat :=
  Nat.add ec70991_6921_1_1745 ec70991_6921_1_2157

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2247 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103328) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103328) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103328) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) d t :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2248 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103328) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103328) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103328) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_574 d) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2249 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2250 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103328) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103328) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103328) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_574 d) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2252 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2251 r I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2251 r I A ec_h1 C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2251 r I A ec_h1 C) (Nat.add k l) Bool.true :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_2251 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2253 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2251 r I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2251 r I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_2251 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2254 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2251 r I A ec_h1 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2251 r I A ec_h1 C) (Nat.mul (Nat.succ n) k) s :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_2251 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2255 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2251 r I A ec_h1 C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2251 r I A ec_h1 C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2251 r I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_6921_1_2251 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2256 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2251 r I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2251 r I A ec_h1 C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2251 r I A ec_h1 C) (Nat.add k l) Bool.false :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_6921_1_2251 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2257 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2251 r I A ec_h1 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2251 r I A ec_h1 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2251 r I A ec_h1 C) (Nat.add k l) (Bool.or s t) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_2251 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2271 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2272 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119056) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119056) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119056) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_852 d) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2274 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119056) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119056) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119056) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) d t :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2275 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119056) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119056) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119056) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_852 d) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2276 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_2273 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2277 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_6921_1_2273 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2278 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_6921_1_2273 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2279 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_2273 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2280 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_2273 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2281 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_6921_1_2273 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2282 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_2273 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2283 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_2273 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2285 :
    Nat :=
  Nat.add ec70991_6921_1_1962 ec70991_6921_1_2129

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2295 :
    Nat :=
  Nat.add ec70991_6921_1_2137 ec70991_6921_1_2039

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2297 :
    Nat :=
  Nat.add ec70991_6921_1_1986 ec70991_6921_1_2173

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2298 :
    Nat :=
  Nat.add ec70991_6921_1_2009 ec70991_6921_1_2166

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2300 :
    Nat :=
  Nat.add ec70991_6921_1_2073 ec70991_6921_1_2110

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2304 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129808) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) d t :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2305 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_829 d) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2306 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_829 d) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2307 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2309 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2310 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 105968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 105968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 105968) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) d t :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2311 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 105968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 105968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 105968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_854 d) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2313 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 105968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 105968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 105968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_854 d) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2318 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_2314 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2319 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_6921_1_2314 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2322 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_2314 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2323 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_6921_1_2308 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2324 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_2314 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2325 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_6921_1_2314 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2326 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_2314 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2328 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_2308 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2330 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_6921_1_2308 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2331 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_2314 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2332 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_2308 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2333 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_6921_1_2314 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2334 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_6921_1_2314 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2336 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_2308 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2338 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_6921_1_2308 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2339 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_6921_1_2308 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2342 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_6921_1_2308 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2344 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_2308 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2350 :
    Nat :=
  Nat.add ec70991_6921_1_1933 ec70991_6921_1_2220

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2355 :
    Nat :=
  Nat.add ec70991_6921_1_2054 ec70991_6921_1_2190

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2356 :
    Nat :=
  Nat.add ec70991_6921_1_2053 ec70991_6921_1_2187

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2360 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C) ec70991_6921_1_126 ec70991_6921_1_775 :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1810 r I A C ec70991_6921_1_126 ec70991_6921_1_699 ec70991_6921_1_775 (ec70991_6921_1_2217 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2361 :
    Nat :=
  Nat.add ec70991_6921_1_2089 ec70991_6921_1_2158

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2364 :
    Nat :=
  Nat.add ec70991_6921_1_2167 ec70991_6921_1_2108

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2369 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C) ec70991_6921_1_136 (ec70991_6921_1_1251 r I A C) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1802 r I A C ec70991_6921_1_136 (ec70991_6921_1_816 I A C) (ec70991_6921_1_1251 r I A C) (ec70991_6921_1_2216 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2377 :
    Nat :=
  Nat.add ec70991_6921_1_1909 ec70991_6921_1_2285

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2380 :
    Nat :=
  Nat.add ec70991_6921_1_2056 ec70991_6921_1_2244

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2390 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) d t :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2391 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2398 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C) ec70991_6921_1_7 ec70991_6921_1_395 :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1810 r I A C ec70991_6921_1_7 ec70991_6921_1_266 ec70991_6921_1_395 (ec70991_6921_1_2360 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2407 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 33836) ec70991_6921_1_298 (ec70991_6921_1_1752 r I A C) ec70991_6921_1_17 ec70991_6921_1_421 :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1802 r I A C ec70991_6921_1_17 (ec70991_6921_1_979 r I A C) ec70991_6921_1_421 (ec70991_6921_1_2369 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2410 :
    Nat :=
  Nat.add ec70991_6921_1_2138 ec70991_6921_1_2295

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2415 :
    Nat :=
  Nat.add ec70991_6921_1_2238 ec70991_6921_1_2245

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2421 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 65580) ec70991_6921_1_340 (ec70991_6921_1_1747 r I A C)) ec70991_6921_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_340 (nat_lit 1)) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_1803 r I A C (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 65580)) (ec70991_6921_1_2398 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2429 :
    Nat :=
  Nat.add ec70991_6921_1_2151 ec70991_6921_1_2364

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2430 :
    Nat :=
  Nat.add ec70991_6921_1_2224 ec70991_6921_1_2300

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2441 :
    Nat :=
  Nat.add ec70991_6921_1_2237 ec70991_6921_1_2361

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2446 :
    Nat :=
  Nat.add ec70991_6921_1_2243 ec70991_6921_1_2377

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2447 :
    Nat :=
  Nat.add ec70991_6921_1_2350 ec70991_6921_1_2298

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2472 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) ec70991_6921_1_522 (ec70991_6921_1_2144 r I A ec_h1 C) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2247 r I A ec_h1 C ec70991_6921_1_522 (ec70991_6921_1_1538 r I A C) (ec70991_6921_1_2144 r I A ec_h1 C) (ec70991_6921_1_2249 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2476 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) ec70991_6921_1_813 (ec70991_6921_1_2227 r n I A ec_h1 C) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2274 r n I A ec_h1 C ec70991_6921_1_813 ec70991_6921_1_98 (ec70991_6921_1_2227 r n I A ec_h1 C) (ec70991_6921_1_2271 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2488 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) ec70991_6921_1_784 (ec70991_6921_1_2262 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2310 r n I A C ec70991_6921_1_784 ec70991_6921_1_98 (ec70991_6921_1_2262 r n I A C) (ec70991_6921_1_2307 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2489 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) ec70991_6921_1_799 (ec70991_6921_1_2264 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2304 r n I A C ec70991_6921_1_799 ec70991_6921_1_98 (ec70991_6921_1_2264 r n I A C) (ec70991_6921_1_2309 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2521 :
    Nat :=
  Nat.add ec70991_6921_1_2429 ec70991_6921_1_2410

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2524 :
    Nat :=
  Nat.add ec70991_6921_1_2380 ec70991_6921_1_2447

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2532 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_2528 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2557 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) ec70991_6921_1_380 (ec70991_6921_1_1965 r I A ec_h1 C) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2247 r I A ec_h1 C ec70991_6921_1_380 (ec70991_6921_1_1662 r I A ec_h1 C) (ec70991_6921_1_1965 r I A ec_h1 C) (ec70991_6921_1_2472 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2558 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) ec70991_6921_1_344 (ec70991_6921_1_2367 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2390 r I ec_h0 A C ec70991_6921_1_344 (ec70991_6921_1_1395 r I A C) (ec70991_6921_1_2367 r I ec_h0 A C) (ec70991_6921_1_2391 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2562 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) ec70991_6921_1_764 (ec70991_6921_1_2194 r n I A ec_h1 C) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2274 r n I A ec_h1 C ec70991_6921_1_764 ec70991_6921_1_91 (ec70991_6921_1_2194 r n I A ec_h1 C) (ec70991_6921_1_2476 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2566 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) ec70991_6921_1_743 (ec70991_6921_1_2235 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2310 r n I A C ec70991_6921_1_743 ec70991_6921_1_91 (ec70991_6921_1_2235 r n I A C) (ec70991_6921_1_2488 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2567 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) ec70991_6921_1_753 (ec70991_6921_1_2239 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2304 r n I A C ec70991_6921_1_753 ec70991_6921_1_91 (ec70991_6921_1_2239 r n I A C) (ec70991_6921_1_2489 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2568 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C)) (ec70991_6921_1_944 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_574 ec70991_6921_1_353) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2250 r I A ec_h1 C ec70991_6921_1_353 (ec70991_6921_1_944 r I A C) (ec70991_6921_1_1787 r I A ec_h1 C) (ec70991_6921_1_2557 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2569 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) ec70991_6921_1_353 (ec70991_6921_1_1787 r I A ec_h1 C) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2247 r I A ec_h1 C ec70991_6921_1_353 (ec70991_6921_1_944 r I A C) (ec70991_6921_1_1787 r I A ec_h1 C) (ec70991_6921_1_2557 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2571 :
    Nat :=
  Nat.add ec70991_6921_1_2446 ec70991_6921_1_2521

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2574 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) ec70991_6921_1_705 (ec70991_6921_1_2170 r n I A C) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2274 r n I A ec_h1 C ec70991_6921_1_705 (ec70991_6921_1_252 A ec_h1) (ec70991_6921_1_2170 r n I A C) (ec70991_6921_1_2562 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2575 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) ec70991_6921_1_182 (ec70991_6921_1_1700 r I A C) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2247 r I A ec_h1 C ec70991_6921_1_182 (ec70991_6921_1_160 A ec_h1) (ec70991_6921_1_1700 r I A C) (ec70991_6921_1_2569 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2577 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) ec70991_6921_1_202 (ec70991_6921_1_2260 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2390 r I ec_h0 A C ec70991_6921_1_202 (ec70991_6921_1_1887 r I ec_h0 A C) (ec70991_6921_1_2260 r I ec_h0 A C) (ec70991_6921_1_2558 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2580 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) ec70991_6921_1_706 (ec70991_6921_1_2218 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2304 r n I A C ec70991_6921_1_706 (ec70991_6921_1_33 n) (ec70991_6921_1_2218 r I A C) (ec70991_6921_1_2567 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2581 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) ec70991_6921_1_704 (ec70991_6921_1_2219 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2310 r n I A C ec70991_6921_1_704 (ec70991_6921_1_33 n) (ec70991_6921_1_2219 r I A C) (ec70991_6921_1_2566 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2582 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) ec70991_6921_1_134 (ec70991_6921_1_1214 r I A C) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2247 r I A ec_h1 C ec70991_6921_1_134 (ec70991_6921_1_942 r I A C) (ec70991_6921_1_1214 r I A C) (ec70991_6921_1_2575 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2584 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)) (ec70991_6921_1_33 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_852 ec70991_6921_1_679) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2275 r n I A ec_h1 C ec70991_6921_1_679 (ec70991_6921_1_33 n) (ec70991_6921_1_2117 r I A C) (ec70991_6921_1_2574 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2585 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) ec70991_6921_1_679 (ec70991_6921_1_2117 r I A C) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2274 r n I A ec_h1 C ec70991_6921_1_679 (ec70991_6921_1_33 n) (ec70991_6921_1_2117 r I A C) (ec70991_6921_1_2574 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2586 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) ec70991_6921_1_29 ec70991_6921_1_437 :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2247 r I A ec_h1 C ec70991_6921_1_29 (ec70991_6921_1_943 r I A C) ec70991_6921_1_437 (ec70991_6921_1_2582 r I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2588 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) ec70991_6921_1_668 (ec70991_6921_1_2179 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2304 r n I A C ec70991_6921_1_668 ec70991_6921_1_707 (ec70991_6921_1_2179 r I A C) (ec70991_6921_1_2580 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2589 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) ec70991_6921_1_662 (ec70991_6921_1_2178 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2310 r n I A C ec70991_6921_1_662 ec70991_6921_1_707 (ec70991_6921_1_2178 r I A C) (ec70991_6921_1_2581 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2592 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) ec70991_6921_1_611 (ec70991_6921_1_2076 r I A C) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2274 r n I A ec_h1 C ec70991_6921_1_611 ec70991_6921_1_707 (ec70991_6921_1_2076 r I A C) (ec70991_6921_1_2585 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2596 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) ec70991_6921_1_626 (ec70991_6921_1_2101 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2310 r n I A C ec70991_6921_1_626 (ec70991_6921_1_822 I A C) (ec70991_6921_1_2101 r I A C) (ec70991_6921_1_2589 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2597 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) ec70991_6921_1_625 (ec70991_6921_1_2103 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2304 r n I A C ec70991_6921_1_625 (ec70991_6921_1_823 I A C) (ec70991_6921_1_2103 r I A C) (ec70991_6921_1_2588 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2600 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) ec70991_6921_1_568 (ec70991_6921_1_2036 r I A C) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2274 r n I A ec_h1 C ec70991_6921_1_568 (ec70991_6921_1_270 I A C) (ec70991_6921_1_2036 r I A C) (ec70991_6921_1_2592 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2603 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) ec70991_6921_1_503 (ec70991_6921_1_1976 r I A C) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2274 r n I A ec_h1 C ec70991_6921_1_503 (ec70991_6921_1_24 r) (ec70991_6921_1_1976 r I A C) (ec70991_6921_1_2600 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2604 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) ec70991_6921_1_599 (ec70991_6921_1_2041 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2304 r n I A C ec70991_6921_1_599 (ec70991_6921_1_974 r I A C) (ec70991_6921_1_2041 r I A C) (ec70991_6921_1_2597 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2605 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) ec70991_6921_1_567 (ec70991_6921_1_2040 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2310 r n I A C ec70991_6921_1_567 (ec70991_6921_1_981 r I A C) (ec70991_6921_1_2040 r I A C) (ec70991_6921_1_2596 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2609 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) ec70991_6921_1_401 (ec70991_6921_1_1842 r I A C) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2274 r n I A ec_h1 C ec70991_6921_1_401 (ec70991_6921_1_816 I A C) (ec70991_6921_1_1842 r I A C) (ec70991_6921_1_2603 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2611 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) ec70991_6921_1_531 (ec70991_6921_1_1963 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2310 r n I A C ec70991_6921_1_531 (ec70991_6921_1_270 I A C) (ec70991_6921_1_1963 r I A C) (ec70991_6921_1_2605 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2612 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) ec70991_6921_1_495 (ec70991_6921_1_1964 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2304 r n I A C ec70991_6921_1_495 (ec70991_6921_1_270 I A C) (ec70991_6921_1_1964 r I A C) (ec70991_6921_1_2604 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2613 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C)) (ec70991_6921_1_270 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_854 ec70991_6921_1_531) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2311 r n I A C ec70991_6921_1_531 (ec70991_6921_1_270 I A C) (ec70991_6921_1_1963 r I A C) (ec70991_6921_1_2605 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2614 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)) (ec70991_6921_1_270 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_829 ec70991_6921_1_495) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2306 r n I A C ec70991_6921_1_495 (ec70991_6921_1_270 I A C) (ec70991_6921_1_1964 r I A C) (ec70991_6921_1_2604 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2616 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) ec70991_6921_1_335 ec70991_6921_1_1489 :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2274 r n I A ec_h1 C ec70991_6921_1_335 (ec70991_6921_1_979 r I A C) ec70991_6921_1_1489 (ec70991_6921_1_2609 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2617 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) ec70991_6921_1_420 (ec70991_6921_1_1907 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2310 r n I A C ec70991_6921_1_420 (ec70991_6921_1_24 r) (ec70991_6921_1_1907 r I A C) (ec70991_6921_1_2611 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2618 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) ec70991_6921_1_387 (ec70991_6921_1_1908 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2304 r n I A C ec70991_6921_1_387 (ec70991_6921_1_24 r) (ec70991_6921_1_1908 r I A C) (ec70991_6921_1_2612 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2622 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)) ec70991_6921_1_699 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_852 ec70991_6921_1_204) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2275 r n I A ec_h1 C ec70991_6921_1_204 ec70991_6921_1_699 ec70991_6921_1_987 (ec70991_6921_1_2616 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2623 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_699) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_852 ec70991_6921_1_204) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2272 r n I A ec_h1 C ec70991_6921_1_204 ec70991_6921_1_699 ec70991_6921_1_987 (ec70991_6921_1_2616 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2624 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) ec70991_6921_1_204 ec70991_6921_1_987 :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2274 r n I A ec_h1 C ec70991_6921_1_204 ec70991_6921_1_699 ec70991_6921_1_987 (ec70991_6921_1_2616 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2625 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) ec70991_6921_1_274 (ec70991_6921_1_1726 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2304 r n I A C ec70991_6921_1_274 (ec70991_6921_1_816 I A C) (ec70991_6921_1_1726 r I A C) (ec70991_6921_1_2618 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2626 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) ec70991_6921_1_275 (ec70991_6921_1_1725 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2310 r n I A C ec70991_6921_1_275 (ec70991_6921_1_816 I A C) (ec70991_6921_1_1725 r I A C) (ec70991_6921_1_2617 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2628 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) ec70991_6921_1_132 ec70991_6921_1_694 :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2274 r n I A ec_h1 C ec70991_6921_1_132 ec70991_6921_1_266 ec70991_6921_1_694 (ec70991_6921_1_2624 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2632 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) ec70991_6921_1_224 ec70991_6921_1_1207 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2310 r n I A C ec70991_6921_1_224 (ec70991_6921_1_979 r I A C) ec70991_6921_1_1207 (ec70991_6921_1_2626 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2633 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) ec70991_6921_1_218 ec70991_6921_1_1209 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2304 r n I A C ec70991_6921_1_218 (ec70991_6921_1_979 r I A C) ec70991_6921_1_1209 (ec70991_6921_1_2625 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2634 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) ec70991_6921_1_40 ec70991_6921_1_427 :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2274 r n I A ec_h1 C ec70991_6921_1_40 ec70991_6921_1_97 ec70991_6921_1_427 (ec70991_6921_1_2628 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2636 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_699) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_829 ec70991_6921_1_106) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2305 r n I A C ec70991_6921_1_106 ec70991_6921_1_699 ec70991_6921_1_692 (ec70991_6921_1_2633 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2637 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)) ec70991_6921_1_699 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_829 ec70991_6921_1_106) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2306 r n I A C ec70991_6921_1_106 ec70991_6921_1_699 ec70991_6921_1_692 (ec70991_6921_1_2633 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2638 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C)) ec70991_6921_1_699 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_854 ec70991_6921_1_122) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2311 r n I A C ec70991_6921_1_122 ec70991_6921_1_699 ec70991_6921_1_690 (ec70991_6921_1_2632 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2639 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) ec70991_6921_1_106 ec70991_6921_1_692 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2304 r n I A C ec70991_6921_1_106 ec70991_6921_1_699 ec70991_6921_1_692 (ec70991_6921_1_2633 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2640 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_699) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_854 ec70991_6921_1_122) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2313 r n I A C ec70991_6921_1_122 ec70991_6921_1_699 ec70991_6921_1_690 (ec70991_6921_1_2632 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2641 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) ec70991_6921_1_122 ec70991_6921_1_690 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2310 r n I A C ec70991_6921_1_122 ec70991_6921_1_699 ec70991_6921_1_690 (ec70991_6921_1_2632 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2644 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 105968) ec70991_6921_1_854 (ec70991_6921_1_2289 r n I A C) ec70991_6921_1_59 ec70991_6921_1_311 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2310 r n I A C ec70991_6921_1_59 ec70991_6921_1_155 ec70991_6921_1_311 (ec70991_6921_1_2641 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2645 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) ec70991_6921_1_16 ec70991_6921_1_324 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2304 r n I A C ec70991_6921_1_16 ec70991_6921_1_155 ec70991_6921_1_324 (ec70991_6921_1_2639 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2663 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) ec70991_6921_1_1778 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1720 ec70991_6921_1_1778) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2336 r n I A C ec70991_6921_1_1720 ec70991_6921_1_1778 Bool.false Bool.false (ec70991_6921_1_2328 r n I A C ec70991_6921_1_1689 Bool.false (nat_lit 1791) (ec70991_6921_1_2342 r n I A C ec70991_6921_1_699 ec70991_6921_1_98 ec70991_6921_1_950 ec70991_6921_1_1290 (ec70991_6921_1_2640 r n I A C) (ec70991_6921_1_2311 r n I A C ec70991_6921_1_784 ec70991_6921_1_98 (ec70991_6921_1_2262 r n I A C) (ec70991_6921_1_2307 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2664 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) ec70991_6921_1_1775 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1721 ec70991_6921_1_1775) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2326 r n I A C ec70991_6921_1_1721 ec70991_6921_1_1775 Bool.false Bool.false (ec70991_6921_1_2331 r n I A C ec70991_6921_1_1692 Bool.false (nat_lit 2303) (ec70991_6921_1_2319 r n I A C ec70991_6921_1_699 ec70991_6921_1_98 ec70991_6921_1_948 ec70991_6921_1_1300 (ec70991_6921_1_2636 r n I A C) (ec70991_6921_1_2306 r n I A C ec70991_6921_1_799 ec70991_6921_1_98 (ec70991_6921_1_2264 r n I A C) (ec70991_6921_1_2309 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2669 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_816 I A C) (ec70991_6921_1_429 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1171 ec70991_6921_1_1084) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2281 r n I A ec_h1 C (ec70991_6921_1_429 I A C) (ec70991_6921_1_816 I A C) ec70991_6921_1_1171 ec70991_6921_1_1084 (ec70991_6921_1_2282 r n I A ec_h1 C (ec70991_6921_1_270 I A C) ec70991_6921_1_1131 (nat_lit 19) (ec70991_6921_1_2272 r n I A ec_h1 C ec70991_6921_1_568 (ec70991_6921_1_270 I A C) (ec70991_6921_1_2036 r I A C) (ec70991_6921_1_2592 r n I A ec_h1 C))) (ec70991_6921_1_2275 r n I A ec_h1 C ec70991_6921_1_401 (ec70991_6921_1_816 I A C) (ec70991_6921_1_1842 r I A C) (ec70991_6921_1_2603 r n I A ec_h1 C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2671 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_173 ec70991_6921_1_97)) (Nat.add ec70991_6921_1_1337 ec70991_6921_1_895) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2330 r n I A C ec70991_6921_1_173 ec70991_6921_1_97 ec70991_6921_1_1337 ec70991_6921_1_895 (ec70991_6921_1_2332 r n I A C ec70991_6921_1_98 ec70991_6921_1_1287 (nat_lit 1) (ec70991_6921_1_2313 r n I A C ec70991_6921_1_784 ec70991_6921_1_98 (ec70991_6921_1_2262 r n I A C) (ec70991_6921_1_2307 r n I A C))) (ec70991_6921_1_2313 r n I A C (nat_lit 1) ec70991_6921_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 105968)) (ec70991_6921_1_2644 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2672 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_173 ec70991_6921_1_97)) (Nat.add ec70991_6921_1_1331 ec70991_6921_1_878) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2334 r n I A C ec70991_6921_1_173 ec70991_6921_1_97 ec70991_6921_1_1331 ec70991_6921_1_878 (ec70991_6921_1_2318 r n I A C ec70991_6921_1_98 ec70991_6921_1_1302 (nat_lit 1) (ec70991_6921_1_2305 r n I A C ec70991_6921_1_799 ec70991_6921_1_98 (ec70991_6921_1_2264 r n I A C) (ec70991_6921_1_2309 r n I A C))) (ec70991_6921_1_2305 r n I A C (nat_lit 1) ec70991_6921_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 129808)) (ec70991_6921_1_2645 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2673 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_822 I A C) (ec70991_6921_1_398 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1174 ec70991_6921_1_1137) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2338 r n I A C (ec70991_6921_1_822 I A C) (ec70991_6921_1_398 I A C) ec70991_6921_1_1174 ec70991_6921_1_1137 (ec70991_6921_1_2313 r n I A C ec70991_6921_1_626 (ec70991_6921_1_822 I A C) (ec70991_6921_1_2101 r I A C) (ec70991_6921_1_2589 r n I A C)) (ec70991_6921_1_2323 r n I A C (ec70991_6921_1_270 I A C) ec70991_6921_1_1099 (nat_lit 12) (ec70991_6921_1_2613 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2674 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_823 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec70991_6921_1_270 I A C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1166 ec70991_6921_1_1124) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2325 r n I A C (ec70991_6921_1_823 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec70991_6921_1_270 I A C)) ec70991_6921_1_1166 ec70991_6921_1_1124 (ec70991_6921_1_2305 r n I A C ec70991_6921_1_625 (ec70991_6921_1_823 I A C) (ec70991_6921_1_2103 r I A C) (ec70991_6921_1_2588 r n I A C)) (ec70991_6921_1_2322 r n I A C (ec70991_6921_1_270 I A C) ec70991_6921_1_1105 (nat_lit 10) (ec70991_6921_1_2614 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2679 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_816 I A C) (ec70991_6921_1_24 r))) (Nat.add ec70991_6921_1_1077 ec70991_6921_1_1102) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2278 r n I A ec_h1 C (ec70991_6921_1_816 I A C) (ec70991_6921_1_24 r) ec70991_6921_1_1077 ec70991_6921_1_1102 (ec70991_6921_1_2272 r n I A ec_h1 C ec70991_6921_1_401 (ec70991_6921_1_816 I A C) (ec70991_6921_1_1842 r I A C) (ec70991_6921_1_2603 r n I A ec_h1 C)) (ec70991_6921_1_2272 r n I A ec_h1 C ec70991_6921_1_503 (ec70991_6921_1_24 r) (ec70991_6921_1_1976 r I A C) (ec70991_6921_1_2600 r n I A ec_h1 C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2680 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_823 I A C) (ec70991_6921_1_24 r)) (Nat.add ec70991_6921_1_1165 ec70991_6921_1_1079) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2333 r n I A C (ec70991_6921_1_823 I A C) (ec70991_6921_1_24 r) ec70991_6921_1_1165 ec70991_6921_1_1079 (ec70991_6921_1_2306 r n I A C ec70991_6921_1_625 (ec70991_6921_1_823 I A C) (ec70991_6921_1_2103 r I A C) (ec70991_6921_1_2588 r n I A C)) (ec70991_6921_1_2306 r n I A C ec70991_6921_1_387 (ec70991_6921_1_24 r) (ec70991_6921_1_1908 r I A C) (ec70991_6921_1_2612 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2681 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_822 I A C) (ec70991_6921_1_24 r)) (Nat.add ec70991_6921_1_1173 ec70991_6921_1_1089) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2339 r n I A C (ec70991_6921_1_822 I A C) (ec70991_6921_1_24 r) ec70991_6921_1_1173 ec70991_6921_1_1089 (ec70991_6921_1_2311 r n I A C ec70991_6921_1_626 (ec70991_6921_1_822 I A C) (ec70991_6921_1_2101 r I A C) (ec70991_6921_1_2589 r n I A C)) (ec70991_6921_1_2311 r n I A C ec70991_6921_1_420 (ec70991_6921_1_24 r) (ec70991_6921_1_1907 r I A C) (ec70991_6921_1_2611 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2698 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) ec70991_6921_1_91 ec70991_6921_1_1260 → @Eq.{1} Real ec70991_6921_1_91 ec70991_6921_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1677 ec70991_6921_1_1260) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2342 r n I A C ec70991_6921_1_461 ec70991_6921_1_91 ec70991_6921_1_1677 ec70991_6921_1_1260 (ec70991_6921_1_2671 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2699 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) ec70991_6921_1_91 ec70991_6921_1_1270 → @Eq.{1} Real ec70991_6921_1_91 ec70991_6921_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1663 ec70991_6921_1_1270) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2319 r n I A C ec70991_6921_1_461 ec70991_6921_1_91 ec70991_6921_1_1663 ec70991_6921_1_1270 (ec70991_6921_1_2672 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2700 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2273 r n I A ec_h1 C) (ec70991_6921_1_979 r I A C) ec70991_6921_1_1041 → @Eq.{1} Real (ec70991_6921_1_979 r I A C) (ec70991_6921_1_902 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1622 ec70991_6921_1_1041) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2281 r n I A ec_h1 C (ec70991_6921_1_902 r I A C) (ec70991_6921_1_979 r I A C) ec70991_6921_1_1622 ec70991_6921_1_1041 (ec70991_6921_1_2679 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2702 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_979 r I A C)) (ec70991_6921_1_867 ec70991_6921_1_335) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 119056) ec70991_6921_1_852 (Nat.add (Nat.add ec70991_6921_1_2297 ec70991_6921_1_2430) (Nat.mul (Nat.succ n_1) (Nat.add (ec70991_6921_1_867 ec70991_6921_1_335) (Nat.add ec70991_6921_1_1222 ec70991_6921_1_1031))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)) (Nat.add ec70991_6921_1_2297 ec70991_6921_1_2430) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_6921_1_937 A ec_h1) (ec70991_6921_1_979 r I A C) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C) (Nat.add ec70991_6921_1_2297 ec70991_6921_1_2430) (ec70991_6921_1_937 A ec_h1) (ec70991_6921_1_979 r I A C) (Nat.add ec70991_6921_1_1222 ec70991_6921_1_1031) (ec70991_6921_1_867 ec70991_6921_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_6921_1_2273 r n I A ec_h1 C) (ec70991_6921_1_252 A ec_h1) ec70991_6921_1_763 ec70991_6921_1_1222 ec70991_6921_1_1031 (ec70991_6921_1_2275 r n I A ec_h1 C ec70991_6921_1_705 (ec70991_6921_1_252 A ec_h1) (ec70991_6921_1_2170 r n I A C) (ec70991_6921_1_2562 r n I A ec_h1 C)) (ec70991_6921_1_2279 r n I A ec_h1 C ec70991_6921_1_699 ec70991_6921_1_990 (nat_lit 2) (ec70991_6921_1_2622 r n I A ec_h1 C)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2703 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_91 ec70991_6921_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1693 ec70991_6921_1_1266) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2281 r n I A ec_h1 C ec70991_6921_1_461 ec70991_6921_1_91 ec70991_6921_1_1693 ec70991_6921_1_1266 (ec70991_6921_1_2278 r n I A ec_h1 C ec70991_6921_1_173 ec70991_6921_1_97 ec70991_6921_1_1336 ec70991_6921_1_911 (ec70991_6921_1_2282 r n I A ec_h1 C ec70991_6921_1_98 ec70991_6921_1_1293 (nat_lit 1) (ec70991_6921_1_2272 r n I A ec_h1 C ec70991_6921_1_813 ec70991_6921_1_98 (ec70991_6921_1_2227 r n I A ec_h1 C) (ec70991_6921_1_2271 r n I A ec_h1 C))) (ec70991_6921_1_2272 r n I A ec_h1 C ec70991_6921_1_40 ec70991_6921_1_97 ec70991_6921_1_427 (ec70991_6921_1_2628 r n I A ec_h1 C))) (ec70991_6921_1_2275 r n I A ec_h1 C ec70991_6921_1_764 ec70991_6921_1_91 (ec70991_6921_1_2194 r n I A ec_h1 C) (ec70991_6921_1_2476 r n I A ec_h1 C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2704 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1693 ec70991_6921_1_1266) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2703 r n I A ec_h1 C ec70991_6921_1_478

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2725 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.mul (Nat.succ (nat_lit 2303)) ec70991_6921_1_1944) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2276 r n I A ec_h1 C ec70991_6921_1_1944 Bool.false (nat_lit 2303) (ec70991_6921_1_2704 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2726 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_6921_1_266 (ec70991_6921_1_24 r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_953 ec70991_6921_1_1098) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2280 r n I A ec_h1 C ec70991_6921_1_266 (ec70991_6921_1_24 r) ec70991_6921_1_953 ec70991_6921_1_1098 (ec70991_6921_1_2272 r n I A ec_h1 C ec70991_6921_1_132 ec70991_6921_1_266 ec70991_6921_1_694 (ec70991_6921_1_2624 r n I A ec_h1 C)) (ec70991_6921_1_2275 r n I A ec_h1 C ec70991_6921_1_503 (ec70991_6921_1_24 r) (ec70991_6921_1_1976 r I A C) (ec70991_6921_1_2600 r n I A ec_h1 C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2742 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) ec70991_6921_1_2035 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1954 ec70991_6921_1_2035) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2283 r n I A ec_h1 C ec70991_6921_1_1954 ec70991_6921_1_2035 Bool.false Bool.false (ec70991_6921_1_2725 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2750 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_816 I A C) (ec70991_6921_1_429 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1135 ec70991_6921_1_1033) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2342 r n I A C (ec70991_6921_1_429 I A C) (ec70991_6921_1_816 I A C) ec70991_6921_1_1135 ec70991_6921_1_1033 (ec70991_6921_1_2332 r n I A C (ec70991_6921_1_270 I A C) ec70991_6921_1_1107 (nat_lit 19) (ec70991_6921_1_2313 r n I A C ec70991_6921_1_531 (ec70991_6921_1_270 I A C) (ec70991_6921_1_1963 r I A C) (ec70991_6921_1_2605 r n I A C))) (ec70991_6921_1_2311 r n I A C ec70991_6921_1_275 (ec70991_6921_1_816 I A C) (ec70991_6921_1_1725 r I A C) (ec70991_6921_1_2617 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2751 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_816 I A C) (ec70991_6921_1_429 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1138 ec70991_6921_1_1035) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2319 r n I A C (ec70991_6921_1_429 I A C) (ec70991_6921_1_816 I A C) ec70991_6921_1_1138 ec70991_6921_1_1035 (ec70991_6921_1_2318 r n I A C (ec70991_6921_1_270 I A C) ec70991_6921_1_1100 (nat_lit 19) (ec70991_6921_1_2305 r n I A C ec70991_6921_1_495 (ec70991_6921_1_270 I A C) (ec70991_6921_1_1964 r I A C) (ec70991_6921_1_2604 r n I A C))) (ec70991_6921_1_2306 r n I A C ec70991_6921_1_274 (ec70991_6921_1_816 I A C) (ec70991_6921_1_1726 r I A C) (ec70991_6921_1_2618 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2759 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_816 I A C) (ec70991_6921_1_24 r))) (Nat.add ec70991_6921_1_1046 ec70991_6921_1_1087) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2330 r n I A C (ec70991_6921_1_816 I A C) (ec70991_6921_1_24 r) ec70991_6921_1_1046 ec70991_6921_1_1087 (ec70991_6921_1_2313 r n I A C ec70991_6921_1_275 (ec70991_6921_1_816 I A C) (ec70991_6921_1_1725 r I A C) (ec70991_6921_1_2617 r n I A C)) (ec70991_6921_1_2313 r n I A C ec70991_6921_1_420 (ec70991_6921_1_24 r) (ec70991_6921_1_1907 r I A C) (ec70991_6921_1_2611 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2760 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_816 I A C) (ec70991_6921_1_24 r))) (Nat.add ec70991_6921_1_1043 ec70991_6921_1_1078) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2334 r n I A C (ec70991_6921_1_816 I A C) (ec70991_6921_1_24 r) ec70991_6921_1_1043 ec70991_6921_1_1078 (ec70991_6921_1_2305 r n I A C ec70991_6921_1_274 (ec70991_6921_1_816 I A C) (ec70991_6921_1_1726 r I A C) (ec70991_6921_1_2618 r n I A C)) (ec70991_6921_1_2305 r n I A C ec70991_6921_1_387 (ec70991_6921_1_24 r) (ec70991_6921_1_1908 r I A C) (ec70991_6921_1_2612 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2763 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_91 ec70991_6921_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1663 ec70991_6921_1_1270) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2699 r n I A C (ec70991_6921_1_2306 r n I A C ec70991_6921_1_753 ec70991_6921_1_91 (ec70991_6921_1_2239 r n I A C) (ec70991_6921_1_2489 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2764 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_91 ec70991_6921_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1677 ec70991_6921_1_1260) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2698 r n I A C (ec70991_6921_1_2311 r n I A C ec70991_6921_1_743 ec70991_6921_1_91 (ec70991_6921_1_2235 r n I A C) (ec70991_6921_1_2488 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2765 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1663 ec70991_6921_1_1270) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2763 r n I A C ec70991_6921_1_478

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2766 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1677 ec70991_6921_1_1260) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2764 r n I A C ec70991_6921_1_478

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2767 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_981 r I A C) ec70991_6921_1_763) (Nat.add ec70991_6921_1_1127 ec70991_6921_1_1014) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2339 r n I A C (ec70991_6921_1_981 r I A C) ec70991_6921_1_763 ec70991_6921_1_1127 ec70991_6921_1_1014 (ec70991_6921_1_2311 r n I A C ec70991_6921_1_567 (ec70991_6921_1_981 r I A C) (ec70991_6921_1_2040 r I A C) (ec70991_6921_1_2596 r n I A C)) (ec70991_6921_1_2323 r n I A C ec70991_6921_1_699 ec70991_6921_1_960 (nat_lit 2) (ec70991_6921_1_2638 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2768 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_974 r I A C) ec70991_6921_1_763) (Nat.add ec70991_6921_1_1133 ec70991_6921_1_1006) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2333 r n I A C (ec70991_6921_1_974 r I A C) ec70991_6921_1_763 ec70991_6921_1_1133 ec70991_6921_1_1006 (ec70991_6921_1_2306 r n I A C ec70991_6921_1_599 (ec70991_6921_1_974 r I A C) (ec70991_6921_1_2041 r I A C) (ec70991_6921_1_2597 r n I A C)) (ec70991_6921_1_2322 r n I A C ec70991_6921_1_699 ec70991_6921_1_973 (nat_lit 2) (ec70991_6921_1_2637 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2775 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2308 r n I A C) (ec70991_6921_1_979 r I A C) ec70991_6921_1_1011 → @Eq.{1} Real (ec70991_6921_1_979 r I A C) (ec70991_6921_1_902 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1588 ec70991_6921_1_1011) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2342 r n I A C (ec70991_6921_1_902 r I A C) (ec70991_6921_1_979 r I A C) ec70991_6921_1_1588 ec70991_6921_1_1011 (ec70991_6921_1_2759 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2776 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2314 r n I A C) (ec70991_6921_1_979 r I A C) ec70991_6921_1_992 → @Eq.{1} Real (ec70991_6921_1_979 r I A C) (ec70991_6921_1_902 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1592 ec70991_6921_1_992) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2319 r n I A C (ec70991_6921_1_902 r I A C) (ec70991_6921_1_979 r I A C) ec70991_6921_1_1592 ec70991_6921_1_992 (ec70991_6921_1_2760 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2777 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.mul (Nat.succ (nat_lit 2303)) ec70991_6921_1_1939) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2331 r n I A C ec70991_6921_1_1939 Bool.false (nat_lit 2303) (ec70991_6921_1_2765 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2778 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.mul (Nat.succ (nat_lit 1791)) ec70991_6921_1_1936) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2328 r n I A C ec70991_6921_1_1936 Bool.false (nat_lit 1791) (ec70991_6921_1_2766 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2785 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_699 ec70991_6921_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_880 ec70991_6921_1_990) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2281 r n I A ec_h1 C ec70991_6921_1_155 ec70991_6921_1_699 ec70991_6921_1_880 ec70991_6921_1_990 (ec70991_6921_1_2272 r n I A ec_h1 C (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 119056)) (ec70991_6921_1_2634 r n I A ec_h1 C)) (ec70991_6921_1_2622 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2786 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_880 ec70991_6921_1_990) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2785 r n I A ec_h1 C ec70991_6921_1_939

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2793 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) ec70991_6921_1_2072 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1946 ec70991_6921_1_2072) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2336 r n I A C ec70991_6921_1_1946 ec70991_6921_1_2072 Bool.false Bool.false (ec70991_6921_1_2778 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2794 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) ec70991_6921_1_2074 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1947 ec70991_6921_1_2074) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2326 r n I A C ec70991_6921_1_1947 ec70991_6921_1_2074 Bool.false Bool.false (ec70991_6921_1_2777 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2800 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_6921_1_765 ec70991_6921_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1032 ec70991_6921_1_958) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2280 r n I A ec_h1 C ec70991_6921_1_765 ec70991_6921_1_163 ec70991_6921_1_1032 ec70991_6921_1_958 (ec70991_6921_1_2282 r n I A ec_h1 C ec70991_6921_1_699 ec70991_6921_1_1009 (nat_lit 594) (ec70991_6921_1_2623 r n I A ec_h1 C)) (ec70991_6921_1_2279 r n I A ec_h1 C ec70991_6921_1_97 ec70991_6921_1_918 (nat_lit 256) (ec70991_6921_1_2275 r n I A ec_h1 C ec70991_6921_1_40 ec70991_6921_1_97 ec70991_6921_1_427 (ec70991_6921_1_2628 r n I A ec_h1 C)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2801 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.mul (Nat.succ (nat_lit 7393)) ec70991_6921_1_1488) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2276 r n I A ec_h1 C ec70991_6921_1_1488 Bool.false (nat_lit 7393) (ec70991_6921_1_2786 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2802 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1032 ec70991_6921_1_958) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2800 r n I A ec_h1 C ec70991_6921_1_490

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2813 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_979 r I A C)) (ec70991_6921_1_864 ec70991_6921_1_218) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 129808) ec70991_6921_1_829 (Nat.add (Nat.add ec70991_6921_1_2355 ec70991_6921_1_2415) (Nat.mul (Nat.succ n_1) (Nat.add (ec70991_6921_1_864 ec70991_6921_1_218) (Nat.add ec70991_6921_1_1133 ec70991_6921_1_1006))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)) (Nat.add ec70991_6921_1_2355 ec70991_6921_1_2415) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_6921_1_1406 r I A C) (ec70991_6921_1_979 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C) (Nat.add ec70991_6921_1_2355 ec70991_6921_1_2415) (ec70991_6921_1_1406 r I A C) (ec70991_6921_1_979 r I A C) (Nat.add ec70991_6921_1_1133 ec70991_6921_1_1006) (ec70991_6921_1_864 ec70991_6921_1_218) (ec70991_6921_1_2768 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2814 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.mul (Nat.succ (nat_lit 8)) ec70991_6921_1_1535) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2276 r n I A ec_h1 C ec70991_6921_1_1535 Bool.false (nat_lit 8) (ec70991_6921_1_2802 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2815 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) ec70991_6921_1_2068 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1515 ec70991_6921_1_2068) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2283 r n I A ec_h1 C ec70991_6921_1_1515 ec70991_6921_1_2068 Bool.false Bool.false (ec70991_6921_1_2801 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2819 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_699 ec70991_6921_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_916 ec70991_6921_1_973) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2319 r n I A C ec70991_6921_1_155 ec70991_6921_1_699 ec70991_6921_1_916 ec70991_6921_1_973 (ec70991_6921_1_2305 r n I A C ec70991_6921_1_16 ec70991_6921_1_155 ec70991_6921_1_324 (ec70991_6921_1_2639 r n I A C)) (ec70991_6921_1_2637 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2820 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_699 ec70991_6921_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_922 ec70991_6921_1_960) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2342 r n I A C ec70991_6921_1_155 ec70991_6921_1_699 ec70991_6921_1_922 ec70991_6921_1_960 (ec70991_6921_1_2313 r n I A C ec70991_6921_1_59 ec70991_6921_1_155 ec70991_6921_1_311 (ec70991_6921_1_2641 r n I A C)) (ec70991_6921_1_2638 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2821 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_922 ec70991_6921_1_960) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2820 r n I A C ec70991_6921_1_939

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2822 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_916 ec70991_6921_1_973) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2819 r n I A C ec70991_6921_1_939

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2824 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_981 r I A C) (ec70991_6921_1_897 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1126 ec70991_6921_1_1664) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2338 r n I A C (ec70991_6921_1_981 r I A C) (ec70991_6921_1_897 r I A C) ec70991_6921_1_1126 ec70991_6921_1_1664 (ec70991_6921_1_2313 r n I A C ec70991_6921_1_567 (ec70991_6921_1_981 r I A C) (ec70991_6921_1_2040 r I A C) (ec70991_6921_1_2596 r n I A C)) (ec70991_6921_1_2681 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2825 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_974 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_823 I A C) (ec70991_6921_1_24 r)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1128 ec70991_6921_1_1674) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2325 r n I A C (ec70991_6921_1_974 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_823 I A C) (ec70991_6921_1_24 r)) ec70991_6921_1_1128 ec70991_6921_1_1674 (ec70991_6921_1_2305 r n I A C ec70991_6921_1_599 (ec70991_6921_1_974 r I A C) (ec70991_6921_1_2041 r I A C) (ec70991_6921_1_2597 r n I A C)) (ec70991_6921_1_2680 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2839 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.mul (Nat.succ (nat_lit 5437)) ec70991_6921_1_1479) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2328 r n I A C ec70991_6921_1_1479 Bool.false (nat_lit 5437) (ec70991_6921_1_2821 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2840 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.mul (Nat.succ (nat_lit 7137)) ec70991_6921_1_1480) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2331 r n I A C ec70991_6921_1_1480 Bool.false (nat_lit 7137) (ec70991_6921_1_2822 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2854 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_976 ec70991_6921_1_1063) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2283 r n I A ec_h1 C ec70991_6921_1_976 ec70991_6921_1_1063 Bool.true Bool.false (ec70991_6921_1_2276 r n I A ec_h1 C ec70991_6921_1_907 Bool.true (nat_lit 7393) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_2273 r n I A ec_h1 C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155 (nat_lit 0) ec70991_6921_1_882 (ec70991_6921_1_2277 r n I A ec_h1 C) (ec70991_6921_1_2275 r n I A ec_h1 C (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 119056)) (ec70991_6921_1_2634 r n I A ec_h1 C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec70991_6921_1_2276 r n I A ec_h1 C ec70991_6921_1_1012 Bool.false (nat_lit 127) (ec70991_6921_1_2281 r n I A ec_h1 C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_266 (nat_lit 0) ec70991_6921_1_954 (ec70991_6921_1_2277 r n I A ec_h1 C) (ec70991_6921_1_2275 r n I A ec_h1 C ec70991_6921_1_132 ec70991_6921_1_266 ec70991_6921_1_694 (ec70991_6921_1_2624 r n I A ec_h1 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2855 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_979 r I A C) (ec70991_6921_1_902 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1622 ec70991_6921_1_1041) Bool.false :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2700 r n I A ec_h1 C (ec70991_6921_1_2275 r n I A ec_h1 C ec70991_6921_1_335 (ec70991_6921_1_979 r I A C) ec70991_6921_1_1489 (ec70991_6921_1_2609 r n I A ec_h1 C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2858 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 119056) ec70991_6921_1_852 (Nat.add (Nat.add ec70991_6921_1_2297 ec70991_6921_1_2430) (Nat.mul (Nat.succ n_1) (Nat.add (ec70991_6921_1_867 ec70991_6921_1_335) (Nat.add ec70991_6921_1_1222 ec70991_6921_1_1031))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)) (Nat.add ec70991_6921_1_2297 ec70991_6921_1_2430) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_6921_1_937 A ec_h1) (ec70991_6921_1_979 r I A C) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2702 r n I A ec_h1 C (ec70991_6921_1_2272 r n I A ec_h1 C ec70991_6921_1_335 (ec70991_6921_1_979 r I A C) ec70991_6921_1_1489 (ec70991_6921_1_2609 r n I A ec_h1 C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2859 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 119056) ec70991_6921_1_852 (Nat.add (Nat.add ec70991_6921_1_2297 ec70991_6921_1_2430) (Nat.mul (Nat.succ (nat_lit 127)) (Nat.add (ec70991_6921_1_867 ec70991_6921_1_335) (Nat.add ec70991_6921_1_1222 ec70991_6921_1_1031))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)) (Nat.add ec70991_6921_1_2297 ec70991_6921_1_2430) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_6921_1_937 A ec_h1) (ec70991_6921_1_979 r I A C) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2858 r n I A ec_h1 C (nat_lit 127)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2860 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 119056) ec70991_6921_1_852 (ec70991_6921_1_2258 r n I A ec_h1 C)) (Nat.add ec70991_6921_1_2297 ec70991_6921_1_2430) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_6921_1_937 A ec_h1) (ec70991_6921_1_979 r I A C) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2859 r n I A ec_h1 C (@Eq.refl.{1} Bool Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2864 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_6921_1_765 ec70991_6921_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1015 ec70991_6921_1_909) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2344 r n I A C ec70991_6921_1_765 ec70991_6921_1_163 ec70991_6921_1_1015 ec70991_6921_1_909 (ec70991_6921_1_2332 r n I A C ec70991_6921_1_699 ec70991_6921_1_950 (nat_lit 594) (ec70991_6921_1_2640 r n I A C)) (ec70991_6921_1_2323 r n I A C ec70991_6921_1_97 ec70991_6921_1_885 (nat_lit 256) (ec70991_6921_1_2311 r n I A C (nat_lit 1) ec70991_6921_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 105968)) (ec70991_6921_1_2644 r n I A C)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2865 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_6921_1_765 ec70991_6921_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1003 ec70991_6921_1_906) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2324 r n I A C ec70991_6921_1_765 ec70991_6921_1_163 ec70991_6921_1_1003 ec70991_6921_1_906 (ec70991_6921_1_2318 r n I A C ec70991_6921_1_699 ec70991_6921_1_948 (nat_lit 594) (ec70991_6921_1_2636 r n I A C)) (ec70991_6921_1_2322 r n I A C ec70991_6921_1_97 ec70991_6921_1_893 (nat_lit 256) (ec70991_6921_1_2306 r n I A C (nat_lit 1) ec70991_6921_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 129808)) (ec70991_6921_1_2645 r n I A C)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2866 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1003 ec70991_6921_1_906) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2865 r n I A C ec70991_6921_1_490

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2867 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1015 ec70991_6921_1_909) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2864 r n I A C ec70991_6921_1_490

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2873 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.mul (Nat.succ (nat_lit 8)) ec70991_6921_1_1501) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2331 r n I A C ec70991_6921_1_1501 Bool.false (nat_lit 8) (ec70991_6921_1_2866 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2874 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.mul (Nat.succ (nat_lit 6)) ec70991_6921_1_1512) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2328 r n I A C ec70991_6921_1_1512 Bool.false (nat_lit 6) (ec70991_6921_1_2867 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2891 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) ec70991_6921_1_1796 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1534 ec70991_6921_1_1796) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2326 r n I A C ec70991_6921_1_1534 ec70991_6921_1_1796 Bool.false Bool.true (ec70991_6921_1_2873 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2892 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) ec70991_6921_1_1795 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1533 ec70991_6921_1_1795) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2336 r n I A C ec70991_6921_1_1533 ec70991_6921_1_1795 Bool.false Bool.true (ec70991_6921_1_2874 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2937 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_979 r I A C) (ec70991_6921_1_902 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1592 ec70991_6921_1_992) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2776 r n I A C (ec70991_6921_1_2306 r n I A C ec70991_6921_1_218 (ec70991_6921_1_979 r I A C) ec70991_6921_1_1209 (ec70991_6921_1_2625 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2938 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_979 r I A C) (ec70991_6921_1_902 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1588 ec70991_6921_1_1011) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2775 r n I A C (ec70991_6921_1_2311 r n I A C ec70991_6921_1_224 (ec70991_6921_1_979 r I A C) ec70991_6921_1_1207 (ec70991_6921_1_2626 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2940 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec70991_6921_1_979 r I A C) (ec70991_6921_1_1017 r I A C ec70991_6921_1_763) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_996 ec70991_6921_1_1602) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2344 r n I A C (ec70991_6921_1_979 r I A C) (ec70991_6921_1_1017 r I A C ec70991_6921_1_763) ec70991_6921_1_996 ec70991_6921_1_1602 (ec70991_6921_1_2313 r n I A C ec70991_6921_1_224 (ec70991_6921_1_979 r I A C) ec70991_6921_1_1207 (ec70991_6921_1_2626 r n I A C)) (ec70991_6921_1_2767 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2952 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 129808) ec70991_6921_1_829 (Nat.add (Nat.add ec70991_6921_1_2355 ec70991_6921_1_2415) (Nat.mul (Nat.succ n_1) (Nat.add (ec70991_6921_1_864 ec70991_6921_1_218) (Nat.add ec70991_6921_1_1133 ec70991_6921_1_1006))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)) (Nat.add ec70991_6921_1_2355 ec70991_6921_1_2415) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_6921_1_1406 r I A C) (ec70991_6921_1_979 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2813 r n I A C (ec70991_6921_1_2305 r n I A C ec70991_6921_1_218 (ec70991_6921_1_979 r I A C) ec70991_6921_1_1209 (ec70991_6921_1_2625 r n I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2953 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 129808) ec70991_6921_1_829 (Nat.add (Nat.add ec70991_6921_1_2355 ec70991_6921_1_2415) (Nat.mul (Nat.succ (nat_lit 255)) (Nat.add (ec70991_6921_1_864 ec70991_6921_1_218) (Nat.add ec70991_6921_1_1133 ec70991_6921_1_1006))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)) (Nat.add ec70991_6921_1_2355 ec70991_6921_1_2415) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_6921_1_1406 r I A C) (ec70991_6921_1_979 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2952 r n I A C (nat_lit 255)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2954 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 129808) ec70991_6921_1_829 (ec70991_6921_1_2288 r n I A C)) (Nat.add ec70991_6921_1_2355 ec70991_6921_1_2415) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_6921_1_1406 r I A C) (ec70991_6921_1_979 r I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2953 r n I A C (@Eq.refl.{1} Bool Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2979 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1732 ec70991_6921_1_1567) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2283 r n I A ec_h1 C ec70991_6921_1_1732 ec70991_6921_1_1567 Bool.false Bool.false (ec70991_6921_1_2276 r n I A ec_h1 C ec70991_6921_1_1716 Bool.false (nat_lit 2303) (ec70991_6921_1_2281 r n I A ec_h1 C ec70991_6921_1_699 ec70991_6921_1_98 ec70991_6921_1_1009 ec70991_6921_1_1297 (ec70991_6921_1_2623 r n I A ec_h1 C) (ec70991_6921_1_2275 r n I A ec_h1 C ec70991_6921_1_813 ec70991_6921_1_98 (ec70991_6921_1_2227 r n I A ec_h1 C) (ec70991_6921_1_2271 r n I A ec_h1 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec70991_6921_1_2814 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3016 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1022 ec70991_6921_1_1521) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2326 r n I A C ec70991_6921_1_1022 ec70991_6921_1_1521 Bool.true Bool.false (ec70991_6921_1_2331 r n I A C ec70991_6921_1_965 Bool.true (nat_lit 7137) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_2314 r n I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155 (nat_lit 0) ec70991_6921_1_929 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_6921_1_2314 r n I A C)) (ec70991_6921_1_2306 r n I A C ec70991_6921_1_16 ec70991_6921_1_155 ec70991_6921_1_324 (ec70991_6921_1_2639 r n I A C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec70991_6921_1_2840 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3017 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1023 ec70991_6921_1_1517) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2336 r n I A C ec70991_6921_1_1023 ec70991_6921_1_1517 Bool.true Bool.false (ec70991_6921_1_2328 r n I A C ec70991_6921_1_956 Bool.true (nat_lit 5437) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_2308 r n I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155 (nat_lit 0) ec70991_6921_1_923 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_6921_1_2308 r n I A C)) (ec70991_6921_1_2311 r n I A C ec70991_6921_1_59 ec70991_6921_1_155 ec70991_6921_1_311 (ec70991_6921_1_2641 r n I A C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec70991_6921_1_2839 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3170 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1954 ec70991_6921_1_2035) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2742 r n I A ec_h1 C (ec70991_6921_1_2979 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3181 :
    ∀ (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) ec70991_6921_1_2300 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_2224 ec70991_6921_1_2300) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2283 r n I A ec_h1 C ec70991_6921_1_2224 ec70991_6921_1_2300 Bool.false Bool.false (ec70991_6921_1_3170 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3273 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1533 ec70991_6921_1_1795) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2892 r n I A C (ec70991_6921_1_3017 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3274 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1534 ec70991_6921_1_1796) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2891 r n I A C (ec70991_6921_1_3016 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3280 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) ec70991_6921_1_2190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_2054 ec70991_6921_1_2190) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2326 r n I A C ec70991_6921_1_2054 ec70991_6921_1_2190 Bool.true Bool.false (ec70991_6921_1_3274 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3281 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) ec70991_6921_1_2187 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_2053 ec70991_6921_1_2187) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2336 r n I A C ec70991_6921_1_2053 ec70991_6921_1_2187 Bool.true Bool.false (ec70991_6921_1_3273 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3696 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103328) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103328) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103328) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_574 d) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2250 r I A ec_h1 C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3698 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2251 r I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2251 r I A ec_h1 C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2251 r I A ec_h1 C) (Nat.add k l) Bool.true :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2252 r I A ec_h1 C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3699 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103328) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103328) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103328) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_574 d) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2248 r I A ec_h1 C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3700 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2251 r I A ec_h1 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2251 r I A ec_h1 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2251 r I A ec_h1 C) (Nat.add k l) (Bool.or s t) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2257 r I A ec_h1 C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3701 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 36893488147419103328) ec70991_6921_1_574 (ec70991_6921_1_2233 r I A ec_h1 C) ec70991_6921_1_522 (ec70991_6921_1_2144 r I A ec_h1 C) :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2472 r I A ec_h1 C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3702 :
    ∀ (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2251 r I A ec_h1 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2251 r I A ec_h1 C) (Nat.mul (Nat.succ n) k) s :=
  fun (r : Real) (I A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2254 r I A ec_h1 C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3719 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_780 I A C) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_780 I A C) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_792 I A C

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Boundary_ChartBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Setup of bounds for charts

Work in a rational ultraproduct field with distinguished height scale.
A `Menu` is a family of charts of rational coordinates, including a
base chart such that all the other coordinates are rational functions
in it. Heights are moderate; logarithmic Jacobians nonzero.

We will bound Jacobians in three steps: full cost assuming integer
coordinates; full cost in general; truncated cost.

## Also in this file

Height as half the mean absolute log; on integers, also as
the total of negative logs. Realization of prescribed orders at
finite places. The full (non-truncated) cost.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge

/-! ## Arithmetic -/

lemma hasMean_logv (x : ℚ) : HasMean (fun v => logv v x) 0 := hasMean_log x


/-! ## Realizing orders -/


/-! ## Costs -/

variable {A I : Type} [Fintype I]

lemma light_choice [Finite A] (c : Place ℚ → A)
    {f : A → Place ℚ → ℝ} (hf : ∀ a, Light (f a)) :
    Light fun v => f (c v) v :=
  light_iff_eventually.mpr ((eventually_all.mpr fun a => (hf a).eventually).mono
    (fun v h => h (c v)))

/-! ## Scaling and bounds -/

open Asymptotics


/-! ## Logarithmic Jacobians -/

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end


