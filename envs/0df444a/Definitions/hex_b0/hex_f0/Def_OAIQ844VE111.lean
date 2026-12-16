-- Prove2me | Definitions.hex_b0.hex_f0.Def_OAIQ844VE111
-- name    : OAIQ844VE111
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:29:06.87493+00:00
-- url     : https://prove2.me/theorems/b0f01c03-1096-5a46-946d-f197dd0fd148
-- title:
--   Definitions bundle OAIQ844VE111 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 345 declarations of OpenAI's Lean: 20 definitions and 325 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1096`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1170`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1232`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1277`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1298`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1345`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1547`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1568`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1781`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_1875`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_2107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_615`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_674`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_686`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_712`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_730`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_811`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_833`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_6921_1_883`, `OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.ec74239_1292_1_54`.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_LabelBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelBounds.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean), [`Vojta_Geometry_Jacobian_WittRetraction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/WittRetraction.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE080`, `OAIQ844VE081`, `OAIQ844VE084`, `OAIQ844VE085`, `OAIQ844VE086`, `OAIQ844VE087`, `OAIQ844VE088` and `OAIQ844VE093` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE128`, `OAIQ844VE129` and `OAIQ844VE135`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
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
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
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
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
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
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_d5.hex_7a.Def_OAIQ844VE080
import Definitions.hex_9d.hex_e9.Def_OAIQ844VE081
import Definitions.hex_39.hex_81.Def_OAIQ844VE084
import Definitions.hex_52.hex_cb.Def_OAIQ844VE085
import Definitions.hex_0e.hex_4b.Def_OAIQ844VE086
import Definitions.hex_be.hex_e7.Def_OAIQ844VE087
import Definitions.hex_a4.hex_b6.Def_OAIQ844VE088
import Definitions.hex_98.hex_fd.Def_OAIQ844VE093

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_WittRetraction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ : Type} {p s : ℕ} [Fact p.Prime]
local notation "k" => ZMod p
local notation "P" => WP σ s k

/-! ## Taylor through weight b with cleared scalar denominator -/

/-! ## Integer correction polynomials -/

lemma deg_expandZ {g : MvPolynomial σ ℤ} {C : ℝ} (h : Deg 1 C g) :
    WDeg (wt p) C (aeval wx g : W p s P) := by
  rw [← expandZ]
  exact (h.map _).expandW

variable [NeZero s]

lemma deg_basePoly {g : MvPolynomial σ ℤ} {C : ℝ}
    (h : Deg 1 C g) : Deg (wt p) C (basePoly p s g) := by
  rw [basePoly_def]
  exact (deg_expandZ h).slot_zero

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec70991_6921_1_615 :
    Nat :=
  ec70991_6921_1_604 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_641 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_193 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_124)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_124)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_6921_1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_193 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_193 I A C) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_193 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_124) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_6921_1_347 I A C ec70991_6921_1_124 (@Eq.refl.{1} Bool Bool.true)).2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_642 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_193 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_129)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_129)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_6921_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_193 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_193 I A C) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_193 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_129) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_6921_1_347 I A C ec70991_6921_1_129 (@Eq.refl.{1} Bool Bool.true)).2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_643 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_193 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_142)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_142)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_6921_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_193 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_193 I A C) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_193 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_142) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_6921_1_347 I A C ec70991_6921_1_142 (@Eq.refl.{1} Bool Bool.true)).2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_646 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_193 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_121)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_121)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_6921_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_193 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_6921_1_193 I A C) → @LE.le.{0} Real Real.instLE (ec70991_6921_1_193 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_121) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_6921_1_347 I A C ec70991_6921_1_121 (@Eq.refl.{1} Bool Bool.true)).2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_654 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_142)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_6921_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_193 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_6921_1_643 I A C).2.1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_656 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_121)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_6921_1_121 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_193 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_6921_1_646 I A C).2.1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_658 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_6921_1_193 I A C) ec70991_6921_1_129)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_6921_1_129 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_193 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_6921_1_642 I A C).2.1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_674 :
    Nat :=
  ec70991_6921_1_604 ec70991_6921_1_29

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_686 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_615

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_712 :
    Nat :=
  ec70991_6921_1_604 ec70991_6921_1_134

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_730 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9223372036854775807)) ec70991_6921_1_686

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_735 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero r :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero r (ec70991_6921_1_659 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_811 :
    Nat :=
  ec70991_6921_1_604 ec70991_6921_1_353

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_833 :
    Nat :=
  ec70991_6921_1_604 ec70991_6921_1_380

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_883 :
    Nat :=
  ec70991_6921_1_604 ec70991_6921_1_522

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1096 :
    Nat :=
  Nat.add ec70991_6921_1_674 ec70991_6921_1_712

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1170 :
    Nat :=
  Nat.add ec70991_6921_1_681 ec70991_6921_1_811

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1232 :
    Nat :=
  Nat.add ec70991_6921_1_762 ec70991_6921_1_811

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1277 :
    Nat :=
  Nat.add ec70991_6921_1_800 ec70991_6921_1_811

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1298 :
    Nat :=
  Nat.add ec70991_6921_1_803 ec70991_6921_1_833

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1345 :
    Nat :=
  ec70991_6921_1_81 ec70991_6921_1_1298

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1547 :
    Nat :=
  Nat.add ec70991_6921_1_875 ec70991_6921_1_1096

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1557 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) {b : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_944 r I A C) (ec70991_6921_1_242 I ec_h0 A ec_h1 C ec_h2 u) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_6921_1_944 r I A C) b → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec70991_6921_1_944 r I A C) (ec70991_6921_1_944 r I A C)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) (ec70991_6921_1_242 I ec_h0 A ec_h1 C ec_h2 u) b) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (ec_h2 : DecidableEq.{1} I) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @ec70991_6921_1_1490 r I A C (ec70991_6921_1_242 I ec_h0 A ec_h1 C ec_h2 u)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1568 :
    Nat :=
  ec70991_6921_1_81 ec70991_6921_1_1547

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1781 :
    Nat :=
  Nat.add ec70991_6921_1_1277 ec70991_6921_1_1232

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1875 :
    Nat :=
  Nat.add ec70991_6921_1_1568 ec70991_6921_1_1170

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2107 :
    Nat :=
  Nat.add ec70991_6921_1_1875 ec70991_6921_1_1781

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2230 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1233 I ec_h0)) ec70991_6921_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_177 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1405 I ec_h0 (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70991_6921_1_2165 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2240 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1447 I ec_h0 A C) (ec70991_6921_1_1452 I ec_h0 A C) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec70991_6921_1_899 I ec_h0) (ec70991_6921_1_780 I A C) (ec70991_6921_1_781 I A C) (ec70991_6921_1_1447 I ec_h0 A C) (ec70991_6921_1_1452 I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70991_6921_1_1447 I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70991_6921_1_1452 I ec_h0 A C)) (ec70991_6921_1_365 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2268 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1552 I ec_h0) ec70991_6921_1_21 (ec70991_6921_1_1005 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1643 I ec_h0 ec70991_6921_1_21 (ec70991_6921_1_648 I ec_h0) (ec70991_6921_1_1005 I ec_h0) (ec70991_6921_1_2128 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2270 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1552 I ec_h0)) (ec70991_6921_1_648 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_177 ec70991_6921_1_21) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1634 I ec_h0 ec70991_6921_1_21 (ec70991_6921_1_648 I ec_h0) (ec70991_6921_1_1005 I ec_h0) (ec70991_6921_1_2128 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2358 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_1447 I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_1452 I ec_h0 A C)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec70991_6921_1_1447 I ec_h0 A C) (ec70991_6921_1_1452 I ec_h0 A C) (ec70991_6921_1_2240 I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2492 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_6921_1_850 r I A C).1 ((ec70991_6921_1_643 I A C).1 (ec70991_6921_1_2484 r n I ec_h0 A ec_h1 C h)) (ec70991_6921_1_659 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2493 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_6921_1_835 r I A C).1 ((ec70991_6921_1_642 I A C).1 (ec70991_6921_1_2484 r n I ec_h0 A ec_h1 C h)) (ec70991_6921_1_659 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2498 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_771 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_771 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_6921_1_835 r I A C).2.2.2.2.2.2.2.2.2.2.1 (ec70991_6921_1_2493 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2499 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_772 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_772 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_6921_1_879 r I A C).2.2.2.2.2.2.1 (ec70991_6921_1_2492 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2555 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_270 I A C)) ec70991_6921_1_1595 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 (ec70991_6921_1_270 I A C))) (Nat.mul n_1 ec70991_6921_1_1595) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2531 r n I ec_h0 A C (ec70991_6921_1_270 I A C) ec70991_6921_1_1595

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2578 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C)) (ec70991_6921_1_1887 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_449 ec70991_6921_1_202) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2389 r I ec_h0 A C ec70991_6921_1_202 (ec70991_6921_1_1887 r I ec_h0 A C) (ec70991_6921_1_2260 r I ec_h0 A C) (ec70991_6921_1_2558 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2591 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) ec70991_6921_1_147 (ec70991_6921_1_2022 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2390 r I ec_h0 A C ec70991_6921_1_147 (ec70991_6921_1_2063 r I ec_h0 A C) (ec70991_6921_1_2022 r I ec_h0 A C) (ec70991_6921_1_2577 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2593 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_676 I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_308 (ec70991_6921_1_1259 I A C) (ec70991_6921_1_556 ec70991_6921_1_1271) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_676 I A C) (nat_lit 0) ec70991_6921_1_310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec70991_6921_1_1434 I A C)) (ec70991_6921_1_1438 I A C (nat_lit 1) (ec70991_6921_1_676 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70991_6921_1_2175 I A C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec70991_6921_1_1450 I A C ec70991_6921_1_525 ec70991_6921_1_1271 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_1434 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_193 I A C) (nat_lit 0) ec70991_6921_1_442 (ec70991_6921_1_1449 I A C) (ec70991_6921_1_1437 I A C ec70991_6921_1_10 (ec70991_6921_1_193 I A C) (ec70991_6921_1_774 I A C) (ec70991_6921_1_2044 I A C)) (ec70991_6921_1_2484 r n I ec_h0 A ec_h1 C h)) (ec70991_6921_1_1450 I A C ec70991_6921_1_582 ec70991_6921_1_994 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_1434 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_248 (nat_lit 0) ec70991_6921_1_506 (ec70991_6921_1_1449 I A C) (ec70991_6921_1_1437 I A C ec70991_6921_1_153 ec70991_6921_1_248 (ec70991_6921_1_1020 I A C) (ec70991_6921_1_1436 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_248 ec70991_6921_1_1359)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_6921_1_1434 I A C) (ec70991_6921_1_607 I A C) (ec70991_6921_1_676 I A C) ec70991_6921_1_793 ec70991_6921_1_334 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_6921_1_1434 I A C) (ec70991_6921_1_193 I A C) ec70991_6921_1_248 ec70991_6921_1_441 ec70991_6921_1_517 (ec70991_6921_1_1438 I A C ec70991_6921_1_10 (ec70991_6921_1_193 I A C) (ec70991_6921_1_774 I A C) (ec70991_6921_1_2044 I A C)) (ec70991_6921_1_1438 I A C ec70991_6921_1_153 ec70991_6921_1_248 (ec70991_6921_1_1020 I A C) (ec70991_6921_1_1436 I A C))) (ec70991_6921_1_1437 I A C (nat_lit 1) (ec70991_6921_1_676 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec70991_6921_1_2175 I A C)) (ec70991_6921_1_367 I A C))))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2601 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec70991_6921_1_449 (ec70991_6921_1_2384 r I ec_h0 A C) ec70991_6921_1_55 (ec70991_6921_1_1892 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2390 r I ec_h0 A C ec70991_6921_1_55 (ec70991_6921_1_944 r I A C) (ec70991_6921_1_1892 r I ec_h0 A C) (ec70991_6921_1_2591 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2602 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_899 I ec_h0) (ec70991_6921_1_781 I A C)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_6921_1_1352 I ec_h0 A C).1 (ec70991_6921_1_2590 I ec_h0) ((ec70991_6921_1_646 I A C).1 (ec70991_6921_1_2484 r n I ec_h0 A ec_h1 C h))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2607 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_899 I ec_h0) (ec70991_6921_1_781 I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_899 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_781 I A C))) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_6921_1_1352 I ec_h0 A C).2.2.2.2.2.2.2.2.2.2.1 (ec70991_6921_1_2602 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2610 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_1447 I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_1452 I ec_h0 A C) (ec70991_6921_1_1447 I ec_h0 A C) (ec70991_6921_1_2602 r n I ec_h0 A ec_h1 C h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec70991_6921_1_1447 I ec_h0 A C) (ec70991_6921_1_1452 I ec_h0 A C) (ec70991_6921_1_2240 I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2653 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec70991_6921_1_676 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec70991_6921_1_193 I A C)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_165 (ec70991_6921_1_676 I A C) (ec70991_6921_1_193 I A C) (ec70991_6921_1_2593 r n I ec_h0 A ec_h1 C h) (ec70991_6921_1_280 (ec70991_6921_1_1273 I A C) (Nat.add ec70991_6921_1_1007 ec70991_6921_1_794) (ec70991_6921_1_676 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70991_6921_1_193 I A C)) ec70991_6921_1_345 ec70991_6921_1_523 (ec70991_6921_1_1444 I A C (nat_lit 1) (ec70991_6921_1_676 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70991_6921_1_2177 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_1435 I A C) (ec70991_6921_1_193 I A C) ec70991_6921_1_385 (nat_lit 2) (ec70991_6921_1_1440 I A C ec70991_6921_1_21 (ec70991_6921_1_193 I A C) (ec70991_6921_1_767 I A C) (ec70991_6921_1_2042 I A C))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_6921_1_1435 I A C) ec70991_6921_1_1007 ec70991_6921_1_794 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_6921_1_1435 I A C) (ec70991_6921_1_676 I A C) (ec70991_6921_1_607 I A C) ec70991_6921_1_271 ec70991_6921_1_788 (ec70991_6921_1_1440 I A C (nat_lit 1) (ec70991_6921_1_676 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec70991_6921_1_2177 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_6921_1_1435 I A C) (ec70991_6921_1_193 I A C) ec70991_6921_1_248 ec70991_6921_1_411 ec70991_6921_1_547 (ec70991_6921_1_2174 I A C) (ec70991_6921_1_1444 I A C ec70991_6921_1_117 ec70991_6921_1_248 (ec70991_6921_1_1026 I A C) (ec70991_6921_1_1443 I A C))) (ec70991_6921_1_367 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_6921_1_1435 I A C) ec70991_6921_1_248 (ec70991_6921_1_193 I A C) ec70991_6921_1_524 ec70991_6921_1_411 (ec70991_6921_1_1440 I A C ec70991_6921_1_117 ec70991_6921_1_248 (ec70991_6921_1_1026 I A C) (ec70991_6921_1_1443 I A C)) (ec70991_6921_1_2174 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 48) ec70991_6921_1_186 (ec70991_6921_1_1070 I A C) (Nat.add ec70991_6921_1_745 ec70991_6921_1_1060) ec70991_6921_1_248 (ec70991_6921_1_193 I A C) (ec70991_6921_1_255 ec70991_6921_1_116) (ec70991_6921_1_263 ec70991_6921_1_79) (ec70991_6921_1_1204 I A C ec70991_6921_1_116 ec70991_6921_1_248 (ec70991_6921_1_756 I A C) (ec70991_6921_1_1186 I A C)) (ec70991_6921_1_1198 I A C ec70991_6921_1_79 (ec70991_6921_1_193 I A C) ec70991_6921_1_423 (ec70991_6921_1_1914 I A C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec70991_6921_1_1206 I A C ec70991_6921_1_745 ec70991_6921_1_1060 Bool.false Bool.true (ec70991_6921_1_1215 I A C ec70991_6921_1_248 ec70991_6921_1_155 ec70991_6921_1_492 ec70991_6921_1_319 (ec70991_6921_1_1198 I A C ec70991_6921_1_116 ec70991_6921_1_248 (ec70991_6921_1_756 I A C) (ec70991_6921_1_1186 I A C)) (ec70991_6921_1_2168 I A C) ec70991_6921_1_1083) (ec70991_6921_1_1206 I A C ec70991_6921_1_742 ec70991_6921_1_561 Bool.false Bool.true (ec70991_6921_1_1215 I A C ec70991_6921_1_261 (ec70991_6921_1_193 I A C) ec70991_6921_1_399 ec70991_6921_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_6921_1_1200 I A C) ec70991_6921_1_155 ec70991_6921_1_277 (nat_lit 10) (ec70991_6921_1_1198 I A C (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) (ec70991_6921_1_2080 I A C))) (ec70991_6921_1_1204 I A C ec70991_6921_1_79 (ec70991_6921_1_193 I A C) ec70991_6921_1_423 (ec70991_6921_1_1914 I A C)) (ec70991_6921_1_315 n (ec70991_6921_1_193 I A C) (ec70991_6921_1_315 ec70991_6921_1_665 n (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70991_6921_1_665 ec70991_6921_1_261 ec70991_6921_1_921) (ec70991_6921_1_328 r n I ec_h0 A ec_h1 C h)) (ec70991_6921_1_284 r n I ec_h0 A ec_h1 C h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_6921_1_1200 I A C) ec70991_6921_1_443 Bool.true (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_1200 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155 (nat_lit 0) ec70991_6921_1_319 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_6921_1_1200 I A C)) (ec70991_6921_1_2168 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2654 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_676 I A C) (ec70991_6921_1_1447 I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_676 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_1447 I ec_h0 A C))) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_6921_1_1633 I ec_h0 A C).2.2.2.2.2.2.2.2.2.2.1 ((ec70991_6921_1_1633 I ec_h0 A C).1 (ec70991_6921_1_2593 r n I ec_h0 A ec_h1 C h) (ec70991_6921_1_2610 r n I ec_h0 A ec_h1 C h))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2676 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1174 ec70991_6921_1_1137) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2673 r n I A C (ec70991_6921_1_658 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2677 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1166 ec70991_6921_1_1124) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2674 r n I A C (ec70991_6921_1_641 I A C).2.1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2687 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_943 r I A C) (ec70991_6921_1_1657 I ec_h0 A C)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_6921_1_1866 r I ec_h0 A C).1 (ec70991_6921_1_2493 r n I ec_h0 A ec_h1 C h) ((ec70991_6921_1_716 I A C (ec70991_6921_1_1399 I ec_h0 A C)).1 (ec70991_6921_1_2593 r n I ec_h0 A ec_h1 C h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_1447 I ec_h0 A C) (ec70991_6921_1_1399 I ec_h0 A C) (ec70991_6921_1_2610 r n I ec_h0 A ec_h1 C h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec70991_6921_1_1399 I ec_h0 A C) (ec70991_6921_1_1447 I ec_h0 A C) (ec70991_6921_1_1234 I ec_h0 A C))))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2691 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_943 r I A C) (ec70991_6921_1_1657 I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_943 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_1657 I ec_h0 A C))) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_6921_1_1866 r I ec_h0 A C).2.2.2.2.2.2.2.2.2.2.1 (ec70991_6921_1_2687 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2692 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_1477 I ec_h0 A C) ec70991_6921_1_1484 → @Eq.{1} Real (ec70991_6921_1_1477 I ec_h0 A C) (ec70991_6921_1_1474 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1711 ec70991_6921_1_1484) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2535 r n I ec_h0 A C (ec70991_6921_1_1474 I ec_h0 A C) (ec70991_6921_1_1477 I ec_h0 A C) ec70991_6921_1_1711 ec70991_6921_1_1484 (ec70991_6921_1_2525 r n I ec_h0 A C ec70991_6921_1_1097 (ec70991_6921_1_1474 I ec_h0 A C) (ec70991_6921_1_2474 r n I ec_h0 A C) (ec70991_6921_1_2630 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2693 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70991_6921_1_1887 r I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec70991_6921_1_1395 r I A C))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec70991_6921_1_1887 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec70991_6921_1_1395 r I A C)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_110 (nat_lit 0) (ec70991_6921_1_1887 r I ec_h0 A C) (ec70991_6921_1_1395 r I A C) (ec70991_6921_1_2687 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2695 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1706) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2328 r n I A C ec70991_6921_1_1706 Bool.false (nat_lit 255) (ec70991_6921_1_2676 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2696 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1712) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2331 r n I A C ec70991_6921_1_1712 Bool.false (nat_lit 255) (ec70991_6921_1_2677 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2714 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) ec70991_6921_1_1782 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1734 ec70991_6921_1_1782) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2326 r n I A C ec70991_6921_1_1734 ec70991_6921_1_1782 Bool.false Bool.false (ec70991_6921_1_2696 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2715 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) ec70991_6921_1_1784 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1733 ec70991_6921_1_1784) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2336 r n I A C ec70991_6921_1_1733 ec70991_6921_1_1784 Bool.false Bool.false (ec70991_6921_1_2695 r n I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2727 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_953 ec70991_6921_1_1098) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2726 r n I A ec_h1 C (ec70991_6921_1_682 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2729 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) (Nat.add ec70991_6921_1_493 ec70991_6921_1_677) Bool.false :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2393 r I ec_h0 A C (ec70991_6921_1_1874 r I ec_h0 A C) (ec70991_6921_1_1887 r I ec_h0 A C) ec70991_6921_1_493 ec70991_6921_1_677 (ec70991_6921_1_2388 r I ec_h0 A C (nat_lit 1) (ec70991_6921_1_1874 r I ec_h0 A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec70991_6921_1_2601 r I ec_h0 A C)) (ec70991_6921_1_2578 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec70991_6921_1_943 r I A C) (ec70991_6921_1_1615 I ec_h0 A C) (ec70991_6921_1_1657 I ec_h0 A C) (ec70991_6921_1_1874 r I ec_h0 A C) (ec70991_6921_1_1887 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec70991_6921_1_1075 r I A C (ec70991_6921_1_1615 I ec_h0 A C)) (ec70991_6921_1_1874 r I ec_h0 A C) (ec70991_6921_1_1922 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec70991_6921_1_943 r I A C) (ec70991_6921_1_1615 I ec_h0 A C) (ec70991_6921_1_1169 r I A C) (ec70991_6921_1_1742 I ec_h0 A C) (ec70991_6921_1_1922 r I ec_h0 A C) (ec70991_6921_1_2181 r I A C) (ec70991_6921_1_1642 I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL r (ec70991_6921_1_1049 I A C) (ec70991_6921_1_1742 I ec_h0 A C) (ec70991_6921_1_1898 I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec70991_6921_1_1615 I ec_h0 A C) (ec70991_6921_1_1049 I A C) ec70991_6921_1_155 (ec70991_6921_1_1049 I A C) (ec70991_6921_1_1073 I A C)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec70991_6921_1_1615 I ec_h0 A C) (ec70991_6921_1_943 r I A C) (ec70991_6921_1_1742 I ec_h0 A C) (ec70991_6921_1_1169 r I A C) (ec70991_6921_1_1922 r I ec_h0 A C) (ec70991_6921_1_1642 I ec_h0 A C) (ec70991_6921_1_2181 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR r (ec70991_6921_1_1742 I ec_h0 A C) (ec70991_6921_1_1049 I A C) (ec70991_6921_1_1898 I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec70991_6921_1_1615 I ec_h0 A C) ec70991_6921_1_155 (ec70991_6921_1_1049 I A C) (ec70991_6921_1_1049 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec70991_6921_1_1049 I A C)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70991_6921_1_1887 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec70991_6921_1_606 I A C) (ec70991_6921_1_1330 I ec_h0 A C)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2731 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27792) ec70991_6921_1_1239 (ec70991_6921_1_2523 r n I ec_h0 A C)) (ec70991_6921_1_1709 I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1239 ec70991_6921_1_1108) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2540 r n I ec_h0 A C ec70991_6921_1_1108 (ec70991_6921_1_1709 I ec_h0 A C) (ec70991_6921_1_2456 r n I ec_h0 A C) (ec70991_6921_1_2656 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2733 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_2063 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_1395 r I A C) (ec70991_6921_1_1874 r I ec_h0 A C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) (Nat.add ec70991_6921_1_630 ec70991_6921_1_1016) Bool.false :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2393 r I ec_h0 A C (ec70991_6921_1_2063 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_1395 r I A C) (ec70991_6921_1_1874 r I ec_h0 A C)) ec70991_6921_1_630 ec70991_6921_1_1016 (ec70991_6921_1_2388 r I ec_h0 A C ec70991_6921_1_147 (ec70991_6921_1_2063 r I ec_h0 A C) (ec70991_6921_1_2022 r I ec_h0 A C) (ec70991_6921_1_2577 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_6921_1_2392 r I ec_h0 A C) (ec70991_6921_1_1395 r I A C) (ec70991_6921_1_1874 r I ec_h0 A C) ec70991_6921_1_711 ec70991_6921_1_519 (ec70991_6921_1_2389 r I ec_h0 A C ec70991_6921_1_344 (ec70991_6921_1_1395 r I A C) (ec70991_6921_1_2367 r I ec_h0 A C) (ec70991_6921_1_2391 r I ec_h0 A C)) (ec70991_6921_1_2389 r I ec_h0 A C (nat_lit 1) (ec70991_6921_1_1874 r I ec_h0 A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec70991_6921_1_2601 r I ec_h0 A C)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2737 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) (Nat.add ec70991_6921_1_630 ec70991_6921_1_1016) Bool.false :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2733 r I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec70991_6921_1_1395 r I A C) (ec70991_6921_1_1874 r I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2738 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_1569) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2276 r n I A ec_h1 C ec70991_6921_1_1569 Bool.false (nat_lit 127) (ec70991_6921_1_2727 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2743 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) ec70991_6921_1_1048 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2392 r I ec_h0 A C) (Nat.add ec70991_6921_1_970 ec70991_6921_1_1048) (Bool.or Bool.false Bool.true) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2394 r I ec_h0 A C ec70991_6921_1_970 ec70991_6921_1_1048 Bool.false Bool.true (ec70991_6921_1_2729 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2754 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) ec70991_6921_1_1560 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1598 ec70991_6921_1_1560) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2283 r n I A ec_h1 C ec70991_6921_1_1598 ec70991_6921_1_1560 Bool.false Bool.true (ec70991_6921_1_2738 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2774 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_1681 I ec_h0 A C) ec70991_6921_1_1367 → @Eq.{1} Real (ec70991_6921_1_1681 I ec_h0 A C) (ec70991_6921_1_1709 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1697 ec70991_6921_1_1367) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2535 r n I ec_h0 A C (ec70991_6921_1_1709 I ec_h0 A C) (ec70991_6921_1_1681 I ec_h0 A C) ec70991_6921_1_1697 ec70991_6921_1_1367 (ec70991_6921_1_2718 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2823 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_1439 r I A C) ec70991_6921_1_1601 → @LE.le.{0} Real Real.instLE (ec70991_6921_1_1897 r I ec_h0 A C) (ec70991_6921_1_1439 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1669 ec70991_6921_1_1601) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2538 r n I ec_h0 A C (ec70991_6921_1_1897 r I ec_h0 A C) (ec70991_6921_1_1439 r I A C) ec70991_6921_1_1669 ec70991_6921_1_1601 (ec70991_6921_1_2789 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2862 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1673 ec70991_6921_1_1589) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2861 r n I ec_h0 A C (ec70991_6921_1_656 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2868 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1128 ec70991_6921_1_1674) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2825 r n I A C ((ec70991_6921_1_831 r I A C).2.2.2.2.2.2.2.2.2.2.1 ((ec70991_6921_1_831 r I A C).1 ((ec70991_6921_1_641 I A C).1 (ec70991_6921_1_2484 r n I ec_h0 A ec_h1 C h)) (ec70991_6921_1_659 r n I ec_h0 A ec_h1 C h)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2869 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1126 ec70991_6921_1_1664) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2824 r n I A C (ec70991_6921_1_2498 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2879 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1910) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2331 r n I A C ec70991_6921_1_1910 Bool.false (nat_lit 255) (ec70991_6921_1_2868 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2880 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1912) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2328 r n I A C ec70991_6921_1_1912 Bool.false (nat_lit 255) (ec70991_6921_1_2869 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2883 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_905 r I A C) ec70991_6921_1_2037 → @Eq.{1} Real (ec70991_6921_1_982 r I A C) (ec70991_6921_1_905 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1650 ec70991_6921_1_2037) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2530 r n I ec_h0 A C (ec70991_6921_1_982 r I A C) (ec70991_6921_1_905 r I A C) ec70991_6921_1_1650 ec70991_6921_1_2037 (ec70991_6921_1_2837 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2887 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2314 r n I A C) (Nat.add ec70991_6921_1_1734 ec70991_6921_1_1782) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2714 r n I A C (ec70991_6921_1_2331 r n I A C ec70991_6921_1_1769 Bool.false (nat_lit 2303) (ec70991_6921_1_2319 r n I A C ec70991_6921_1_91 ec70991_6921_1_707 ec70991_6921_1_1257 ec70991_6921_1_1191 (ec70991_6921_1_2305 r n I A C ec70991_6921_1_753 ec70991_6921_1_91 (ec70991_6921_1_2239 r n I A C) (ec70991_6921_1_2489 r n I A C)) (ec70991_6921_1_2306 r n I A C ec70991_6921_1_668 ec70991_6921_1_707 (ec70991_6921_1_2179 r I A C) (ec70991_6921_1_2580 r n I A C)) ec70991_6921_1_827))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2888 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1733 ec70991_6921_1_1784) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2715 r n I A C (ec70991_6921_1_2328 r n I A C ec70991_6921_1_1770 Bool.false (nat_lit 1791) (ec70991_6921_1_2342 r n I A C ec70991_6921_1_91 ec70991_6921_1_707 ec70991_6921_1_1261 ec70991_6921_1_1201 (ec70991_6921_1_2313 r n I A C ec70991_6921_1_743 ec70991_6921_1_91 (ec70991_6921_1_2235 r n I A C) (ec70991_6921_1_2488 r n I A C)) (ec70991_6921_1_2311 r n I A C ec70991_6921_1_662 ec70991_6921_1_707 (ec70991_6921_1_2178 r I A C) (ec70991_6921_1_2581 r n I A C)) ec70991_6921_1_827))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2890 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2024) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2463 r n I ec_h0 A C ec70991_6921_1_2024 Bool.false (nat_lit 255) (ec70991_6921_1_2862 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2898 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) ec70991_6921_1_1868 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2308 r n I A C) (Nat.add ec70991_6921_1_1920 ec70991_6921_1_1868) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2336 r n I A C ec70991_6921_1_1920 ec70991_6921_1_1868 Bool.false Bool.false (ec70991_6921_1_2880 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2915 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_1792 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2033 ec70991_6921_1_1792) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2462 r n I ec_h0 A C ec70991_6921_1_2033 ec70991_6921_1_1792 Bool.false Bool.false (ec70991_6921_1_2890 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2921 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_982 r I A C) ec70991_6921_1_1648 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_714 I A C) (ec70991_6921_1_982 r I A C)) (Nat.add ec70991_6921_1_1629 ec70991_6921_1_1648) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2537 r n I ec_h0 A C (ec70991_6921_1_714 I A C) (ec70991_6921_1_982 r I A C) ec70991_6921_1_1629 ec70991_6921_1_1648 (ec70991_6921_1_2895 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2922 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_1477 I ec_h0 A C)) ec70991_6921_1_1483 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_714 I A C) (ec70991_6921_1_1477 I ec_h0 A C))) (Nat.add ec70991_6921_1_1621 ec70991_6921_1_1483) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2539 r n I ec_h0 A C (ec70991_6921_1_714 I A C) (ec70991_6921_1_1477 I ec_h0 A C) ec70991_6921_1_1621 ec70991_6921_1_1483 (ec70991_6921_1_2894 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2931 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2544 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70991_6921_1_270 I A C)) (Nat.mul (nat_lit 3) ec70991_6921_1_1678) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2556 r n I ec_h0 A C (nat_lit 3) (ec70991_6921_1_2908 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2942 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27792) ec70991_6921_1_1239 (ec70991_6921_1_2523 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_820 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1239 ec70991_6921_1_972) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2543 r n I ec_h0 A C ec70991_6921_1_972 (ec70991_6921_1_820 I A C) (ec70991_6921_1_2411 r n I ec_h0 A C) (ec70991_6921_1_2909 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2959 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_731 I A C (ec70991_6921_1_982 r I A C)) ec70991_6921_1_2030 → @Eq.{1} Real (ec70991_6921_1_1439 r I A C) (ec70991_6921_1_731 I A C (ec70991_6921_1_982 r I A C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1604 ec70991_6921_1_2030) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2530 r n I ec_h0 A C (ec70991_6921_1_1439 r I A C) (ec70991_6921_1_731 I A C (ec70991_6921_1_982 r I A C)) ec70991_6921_1_1604 ec70991_6921_1_2030 (ec70991_6921_1_2935 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2968 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2544 r n I ec_h0 A C) (ec70991_6921_1_382 I A C) ec70991_6921_1_1686 → @Eq.{1} Real (ec70991_6921_1_820 I A C) (ec70991_6921_1_382 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1654 ec70991_6921_1_1686) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2549 r n I ec_h0 A C (ec70991_6921_1_820 I A C) (ec70991_6921_1_382 I A C) ec70991_6921_1_1654 ec70991_6921_1_1686 (ec70991_6921_1_2942 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2983 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70991_6921_1_270 I A C)) (Nat.mul (nat_lit 4) ec70991_6921_1_1581) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2536 r n I ec_h0 A C (ec70991_6921_1_270 I A C) ec70991_6921_1_1581 (nat_lit 4) (ec70991_6921_1_2963 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2984 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (ec70991_6921_1_270 I A C))) (Nat.mul (nat_lit 12) ec70991_6921_1_1595) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2555 r n I ec_h0 A C (nat_lit 12) (ec70991_6921_1_2965 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2985 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70991_6921_1_270 I A C))) (Nat.mul (nat_lit 3) ec70991_6921_1_1595) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2555 r n I ec_h0 A C (nat_lit 3) (ec70991_6921_1_2965 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2994 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1582 ec70991_6921_1_1591) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2993 r n I ec_h0 A C (ec70991_6921_1_654 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3009 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_822 I A C) ec70991_6921_1_1296 → @Eq.{1} Real (ec70991_6921_1_822 I A C) (ec70991_6921_1_398 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1611 ec70991_6921_1_1296) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2535 r n I ec_h0 A C (ec70991_6921_1_398 I A C) (ec70991_6921_1_822 I A C) ec70991_6921_1_1611 ec70991_6921_1_1296 (ec70991_6921_1_2984 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3010 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_820 I A C) ec70991_6921_1_1576 → @Eq.{1} Real (ec70991_6921_1_820 I A C) (ec70991_6921_1_382 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1610 ec70991_6921_1_1576) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2535 r n I ec_h0 A C (ec70991_6921_1_382 I A C) (ec70991_6921_1_820 I A C) ec70991_6921_1_1610 ec70991_6921_1_1576 (ec70991_6921_1_2985 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3011 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1993) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2463 r n I ec_h0 A C ec70991_6921_1_1993 Bool.false (nat_lit 255) (ec70991_6921_1_2994 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3028 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_1929 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2005 ec70991_6921_1_1929) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2462 r n I ec_h0 A C ec70991_6921_1_2005 ec70991_6921_1_1929 Bool.false Bool.false (ec70991_6921_1_3011 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3063 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27792) ec70991_6921_1_1239 (ec70991_6921_1_2523 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1239 ec70991_6921_1_785) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2543 r n I ec_h0 A C ec70991_6921_1_785 ec70991_6921_1_97 (ec70991_6921_1_2362 n I ec_h0 A C) (ec70991_6921_1_3032 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3067 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70991_6921_1_97) (Nat.mul (nat_lit 256) ec70991_6921_1_1543) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2536 r n I ec_h0 A C ec70991_6921_1_97 ec70991_6921_1_1543 (nat_lit 256) (ec70991_6921_1_3045 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3070 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_826 I A C) (ec70991_6921_1_403 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1741 ec70991_6921_1_1603) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2530 r n I ec_h0 A C (ec70991_6921_1_826 I A C) (ec70991_6921_1_403 I A C) ec70991_6921_1_1741 ec70991_6921_1_1603 (ec70991_6921_1_2525 r n I ec_h0 A C ec70991_6921_1_1164 (ec70991_6921_1_826 I A C) (ec70991_6921_1_2497 r n I ec_h0 A C) (ec70991_6921_1_2529 r n I ec_h0 A C)) (ec70991_6921_1_2983 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3071 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1741 ec70991_6921_1_1603) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3070 r n I ec_h0 A C (ec70991_6921_1_654 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3072 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1598 ec70991_6921_1_1560) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2754 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_2854 r n I A ec_h1 C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3087 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) ec70991_6921_1_2173 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2273 r n I A ec_h1 C) (Nat.add ec70991_6921_1_1986 ec70991_6921_1_2173) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2283 r n I A ec_h1 C ec70991_6921_1_1986 ec70991_6921_1_2173 Bool.true Bool.false (ec70991_6921_1_3072 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3088 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27792) ec70991_6921_1_1239 (ec70991_6921_1_2523 r n I ec_h0 A C)) ec70991_6921_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1239 ec70991_6921_1_737) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2540 r n I ec_h0 A C ec70991_6921_1_737 ec70991_6921_1_91 (ec70991_6921_1_2346 n I ec_h0 A C) (ec70991_6921_1_3061 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3089 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27792) ec70991_6921_1_1239 (ec70991_6921_1_2523 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1239 ec70991_6921_1_737) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2543 r n I ec_h0 A C ec70991_6921_1_737 ec70991_6921_1_91 (ec70991_6921_1_2346 n I ec_h0 A C) (ec70991_6921_1_3061 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3091 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2049) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_2049 Bool.false (nat_lit 255) (ec70991_6921_1_3071 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3092 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_707 ec70991_6921_1_1457 → @Eq.{1} Real ec70991_6921_1_707 ec70991_6921_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1531 ec70991_6921_1_1457) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2535 r n I ec_h0 A C ec70991_6921_1_91 ec70991_6921_1_707 ec70991_6921_1_1531 ec70991_6921_1_1457 (ec70991_6921_1_3073 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3103 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_826 I A C) (ec70991_6921_1_24 r)) (Nat.add ec70991_6921_1_1737 ec70991_6921_1_1559) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2537 r n I ec_h0 A C (ec70991_6921_1_826 I A C) (ec70991_6921_1_24 r) ec70991_6921_1_1737 ec70991_6921_1_1559 (ec70991_6921_1_2526 r n I ec_h0 A C ec70991_6921_1_1164 (ec70991_6921_1_826 I A C) (ec70991_6921_1_2497 r n I ec_h0 A C) (ec70991_6921_1_2529 r n I ec_h0 A C)) (ec70991_6921_1_3024 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3112 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_707 ec70991_6921_1_1482 → @Eq.{1} Real ec70991_6921_1_707 ec70991_6921_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1564 ec70991_6921_1_1482) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2545 r n I ec_h0 A C ec70991_6921_1_91 ec70991_6921_1_707 ec70991_6921_1_1564 ec70991_6921_1_1482 (ec70991_6921_1_3089 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3120 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_820 I A C)) ec70991_6921_1_1570 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_936 I ec_h0) (ec70991_6921_1_820 I A C))) (Nat.add ec70991_6921_1_1498 ec70991_6921_1_1570) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2539 r n I ec_h0 A C (ec70991_6921_1_936 I ec_h0) (ec70991_6921_1_820 I A C) ec70991_6921_1_1498 ec70991_6921_1_1570 (ec70991_6921_1_3096 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3135 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1580 ec70991_6921_1_1619) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3133 r n I ec_h0 A C (ec70991_6921_1_656 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3141 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27792) ec70991_6921_1_1239 (ec70991_6921_1_2523 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_1477 I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1239 ec70991_6921_1_680) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2543 r n I ec_h0 A C ec70991_6921_1_680 (ec70991_6921_1_1477 I ec_h0 A C) (ec70991_6921_1_2200 n I ec_h0 A C) (ec70991_6921_1_3115 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3156 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2011) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_2011 Bool.false (nat_lit 255) (ec70991_6921_1_3135 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3163 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2544 r n I ec_h0 A C) (ec70991_6921_1_1474 I ec_h0 A C) ec70991_6921_1_1735 → @Eq.{1} Real (ec70991_6921_1_1477 I ec_h0 A C) (ec70991_6921_1_1474 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1527 ec70991_6921_1_1735) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2549 r n I ec_h0 A C (ec70991_6921_1_1477 I ec_h0 A C) (ec70991_6921_1_1474 I ec_h0 A C) ec70991_6921_1_1527 ec70991_6921_1_1735 (ec70991_6921_1_3141 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3168 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_714 I A C) (ec70991_6921_1_982 r I A C)) (Nat.add ec70991_6921_1_1629 ec70991_6921_1_1648) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2921 r n I ec_h0 A C (ec70991_6921_1_2838 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3169 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec70991_6921_1_1897 r I ec_h0 A C) (ec70991_6921_1_1439 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1669 ec70991_6921_1_1601) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2823 r n I ec_h0 A C (ec70991_6921_1_2934 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3172 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_270 I A C) ec70991_6921_1_1581 → @LE.le.{0} Real Real.instLE (ec70991_6921_1_33 n) (ec70991_6921_1_270 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1468 ec70991_6921_1_1581) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2538 r n I ec_h0 A C (ec70991_6921_1_33 n) (ec70991_6921_1_270 I A C) ec70991_6921_1_1468 ec70991_6921_1_1581 (ec70991_6921_1_3146 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3179 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1476 ec70991_6921_1_1687) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3176 r n I ec_h0 A C (ec70991_6921_1_2358 I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3193 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27792) ec70991_6921_1_1239 (ec70991_6921_1_2523 r n I ec_h0 A C)) ec70991_6921_1_707 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_1239 ec70991_6921_1_566) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2540 r n I ec_h0 A C ec70991_6921_1_566 ec70991_6921_1_707 (ec70991_6921_1_2140 I ec_h0 A C) (ec70991_6921_1_3165 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3196 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_33 n) ec70991_6921_1_1475 → @LE.le.{0} Real Real.instLE ec70991_6921_1_707 (ec70991_6921_1_33 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1451 ec70991_6921_1_1475) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2538 r n I ec_h0 A C ec70991_6921_1_707 (ec70991_6921_1_33 n) ec70991_6921_1_1451 ec70991_6921_1_1475 (ec70991_6921_1_3174 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3200 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1981) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_1981 Bool.false (nat_lit 255) (ec70991_6921_1_3179 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3210 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70991_6921_1_98)) (Nat.mul (nat_lit 1) ec70991_6921_1_1420) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2531 r n I ec_h0 A C ec70991_6921_1_98 ec70991_6921_1_1420 (nat_lit 1) (ec70991_6921_1_3197 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3213 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27792) ec70991_6921_1_1239 (ec70991_6921_1_2523 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_1681 I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1239 ec70991_6921_1_516) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2543 r n I ec_h0 A C ec70991_6921_1_516 (ec70991_6921_1_1681 I ec_h0 A C) (ec70991_6921_1_1941 I ec_h0 A C) (ec70991_6921_1_3191 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3218 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_1854 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1990 ec70991_6921_1_1854) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_1990 ec70991_6921_1_1854 Bool.false Bool.false (ec70991_6921_1_3200 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3227 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_97) ec70991_6921_1_1537 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_173 ec70991_6921_1_97)) (Nat.add ec70991_6921_1_1448 ec70991_6921_1_1537) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2539 r n I ec_h0 A C ec70991_6921_1_173 ec70991_6921_1_97 ec70991_6921_1_1448 ec70991_6921_1_1537 (ec70991_6921_1_3210 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3234 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2544 r n I ec_h0 A C) (ec70991_6921_1_1709 I ec_h0 A C) ec70991_6921_1_1730 → @Eq.{1} Real (ec70991_6921_1_1681 I ec_h0 A C) (ec70991_6921_1_1709 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1467 ec70991_6921_1_1730) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2549 r n I ec_h0 A C (ec70991_6921_1_1681 I ec_h0 A C) (ec70991_6921_1_1709 I ec_h0 A C) ec70991_6921_1_1467 ec70991_6921_1_1730 (ec70991_6921_1_3213 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3244 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70991_6921_1_699)) (Nat.mul (nat_lit 594) ec70991_6921_1_1343) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2531 r n I ec_h0 A C ec70991_6921_1_699 ec70991_6921_1_1343 (nat_lit 594) (ec70991_6921_1_3231 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3249 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27792) ec70991_6921_1_1239 (ec70991_6921_1_2523 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_1239 ec70991_6921_1_290) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2543 r n I ec_h0 A C ec70991_6921_1_290 ec70991_6921_1_98 (ec70991_6921_1_1714 I ec_h0 A C) (ec70991_6921_1_3230 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3250 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_98 ec70991_6921_1_1429 → @Eq.{1} Real ec70991_6921_1_98 ec70991_6921_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1343 ec70991_6921_1_1429) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2535 r n I ec_h0 A C ec70991_6921_1_699 ec70991_6921_1_98 ec70991_6921_1_1343 ec70991_6921_1_1429 (ec70991_6921_1_3231 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3253 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_98 ec70991_6921_1_1426 → @Eq.{1} Real ec70991_6921_1_98 ec70991_6921_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1456 ec70991_6921_1_1426) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2545 r n I ec_h0 A C ec70991_6921_1_699 ec70991_6921_1_98 ec70991_6921_1_1456 ec70991_6921_1_1426 (ec70991_6921_1_3229 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3256 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_820 I A C) (ec70991_6921_1_382 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1654 ec70991_6921_1_1686) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2968 r n I ec_h0 A C (ec70991_6921_1_2931 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3257 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1654 ec70991_6921_1_1686) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3256 r n I ec_h0 A C (ec70991_6921_1_656 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3263 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_6921_1_24 r)) ec70991_6921_1_1565 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_822 I A C) (ec70991_6921_1_24 r))) (Nat.add ec70991_6921_1_1305 ec70991_6921_1_1565) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2539 r n I ec_h0 A C (ec70991_6921_1_822 I A C) (ec70991_6921_1_24 r) ec70991_6921_1_1305 ec70991_6921_1_1565 (ec70991_6921_1_3241 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3264 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2544 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70991_6921_1_98)) (Nat.mul (nat_lit 1) ec70991_6921_1_1424) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2547 r n I ec_h0 A C ec70991_6921_1_98 ec70991_6921_1_1424 (nat_lit 1) (ec70991_6921_1_3249 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3265 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_163 ec70991_6921_1_1566 → @LE.le.{0} Real Real.instLE ec70991_6921_1_765 ec70991_6921_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1366 ec70991_6921_1_1566) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2538 r n I ec_h0 A C ec70991_6921_1_765 ec70991_6921_1_163 ec70991_6921_1_1366 ec70991_6921_1_1566 (ec70991_6921_1_3244 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3271 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1477 I ec_h0 A C) (ec70991_6921_1_1474 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1711 ec70991_6921_1_1484) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2692 r n I ec_h0 A C (ec70991_6921_1_3122 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3275 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_2047) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_2047 Bool.false (nat_lit 127) (ec70991_6921_1_3257 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3276 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1711 ec70991_6921_1_1484) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3271 r n I ec_h0 A C (ec70991_6921_1_2358 I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3286 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_936 I ec_h0) ec70991_6921_1_1494 → @LE.le.{0} Real Real.instLE ec70991_6921_1_266 (ec70991_6921_1_936 I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1265 ec70991_6921_1_1494) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2538 r n I ec_h0 A C ec70991_6921_1_266 (ec70991_6921_1_936 I ec_h0) ec70991_6921_1_1265 ec70991_6921_1_1494 (ec70991_6921_1_3259 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3287 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1320 ec70991_6921_1_1671) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3277 r n I ec_h0 A C (ec70991_6921_1_2423 I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3291 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2544 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_6921_1_97) ec70991_6921_1_1574 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2544 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_173 ec70991_6921_1_97)) (Nat.add ec70991_6921_1_1454 ec70991_6921_1_1574) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2552 r n I ec_h0 A C ec70991_6921_1_173 ec70991_6921_1_97 ec70991_6921_1_1454 ec70991_6921_1_1574 (ec70991_6921_1_3264 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3294 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1477 I ec_h0 A C) (ec70991_6921_1_1474 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1527 ec70991_6921_1_1735) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3163 r n I ec_h0 A C (ec70991_6921_1_2540 r n I ec_h0 A C ec70991_6921_1_1140 (ec70991_6921_1_1474 I ec_h0 A C) (ec70991_6921_1_2477 r n I ec_h0 A C) (ec70991_6921_1_2631 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3296 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1527 ec70991_6921_1_1735) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3294 r n I ec_h0 A C (ec70991_6921_1_2358 I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3297 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1992) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_1992 Bool.false (nat_lit 255) (ec70991_6921_1_3276 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3301 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2231 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2051 ec70991_6921_1_2231) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2051 ec70991_6921_1_2231 Bool.false Bool.false (ec70991_6921_1_3275 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3302 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_6921_1_1275) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2535 r n I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_266 (nat_lit 0) ec70991_6921_1_1275 (ec70991_6921_1_2534 r n I ec_h0 A C) (ec70991_6921_1_3261 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3303 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_6921_1_1275) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3302 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3304 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_699 ec70991_6921_1_1329 → @Eq.{1} Real ec70991_6921_1_699 ec70991_6921_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1230 ec70991_6921_1_1329) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2535 r n I ec_h0 A C ec70991_6921_1_155 ec70991_6921_1_699 ec70991_6921_1_1230 ec70991_6921_1_1329 (ec70991_6921_1_3283 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3305 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1950) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_1950 Bool.false (nat_lit 255) (ec70991_6921_1_3287 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3315 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1556 ec70991_6921_1_1952) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3298 r n I ec_h0 A C (ec70991_6921_1_2499 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3318 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_2025) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_2025 Bool.false (nat_lit 127) (ec70991_6921_1_3296 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3319 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2166 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2009 ec70991_6921_1_2166) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2009 ec70991_6921_1_2166 Bool.false Bool.false (ec70991_6921_1_3297 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3320 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_981 r I A C) (ec70991_6921_1_1681 I ec_h0 A C))) (Nat.add ec70991_6921_1_1731 ec70991_6921_1_1392) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2539 r n I ec_h0 A C (ec70991_6921_1_981 r I A C) (ec70991_6921_1_1681 I ec_h0 A C) ec70991_6921_1_1731 ec70991_6921_1_1392 (ec70991_6921_1_2525 r n I ec_h0 A C ec70991_6921_1_1139 (ec70991_6921_1_981 r I A C) (ec70991_6921_1_2485 r n I ec_h0 A C) (ec70991_6921_1_2595 r n I ec_h0 A C)) (ec70991_6921_1_3216 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3322 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_6921_1_1243) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_6921_1_2528 r n I ec_h0 A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155 (nat_lit 0) ec70991_6921_1_1243 (ec70991_6921_1_2534 r n I ec_h0 A C) (ec70991_6921_1_3284 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3323 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_6921_1_1243) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3322 r n I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3324 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1304) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_1304 Bool.false (nat_lit 255) (ec70991_6921_1_3303 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3328 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2183 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1961 ec70991_6921_1_2183) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_1961 ec70991_6921_1_2183 Bool.false Bool.false (ec70991_6921_1_3305 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3331 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2094) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2463 r n I ec_h0 A C ec70991_6921_1_2094 Bool.false (nat_lit 255) (ec70991_6921_1_3315 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3334 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 9349)) ec70991_6921_1_1268) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_1268 Bool.true (nat_lit 9349) (ec70991_6921_1_3323 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3335 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_820 I A C) (ec70991_6921_1_382 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1610 ec70991_6921_1_1576) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3010 r n I ec_h0 A C (ec70991_6921_1_2997 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3337 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1610 ec70991_6921_1_1576) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3335 r n I ec_h0 A C (ec70991_6921_1_656 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3340 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_982 r I A C) (ec70991_6921_1_905 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1650 ec70991_6921_1_2037) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2883 r n I ec_h0 A C (ec70991_6921_1_3103 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3341 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_1897 r I ec_h0 A C) ec70991_6921_1_1666 → @Eq.{1} Real (ec70991_6921_1_1897 r I ec_h0 A C) (ec70991_6921_1_1881 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1977 ec70991_6921_1_1666) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2535 r n I ec_h0 A C (ec70991_6921_1_1881 r I ec_h0 A C) (ec70991_6921_1_1897 r I ec_h0 A C) ec70991_6921_1_1977 ec70991_6921_1_1666 (ec70991_6921_1_3320 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3342 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2193 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1354 ec70991_6921_1_2193) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_1354 ec70991_6921_1_2193 Bool.false Bool.false (ec70991_6921_1_3324 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3347 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_2294 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2099 ec70991_6921_1_2294) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2462 r n I ec_h0 A C ec70991_6921_1_2099 ec70991_6921_1_2294 Bool.false Bool.false (ec70991_6921_1_3331 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3352 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1650 ec70991_6921_1_2037) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3340 r n I ec_h0 A C (ec70991_6921_1_2499 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3354 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1998) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_1998 Bool.false (nat_lit 255) (ec70991_6921_1_3337 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3364 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2159) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_2159 Bool.false (nat_lit 255) (ec70991_6921_1_3352 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3370 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_1974 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2007 ec70991_6921_1_1974) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2007 ec70991_6921_1_1974 Bool.false Bool.false (ec70991_6921_1_3354 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3371 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1681 I ec_h0 A C) (ec70991_6921_1_1709 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1697 ec70991_6921_1_1367) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2774 r n I ec_h0 A C (ec70991_6921_1_3215 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3373 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_714 I A C) (ec70991_6921_1_1477 I ec_h0 A C))) (Nat.add ec70991_6921_1_1621 ec70991_6921_1_1483) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2922 r n I ec_h0 A C (ec70991_6921_1_3124 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3375 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1681 I ec_h0 A C) (ec70991_6921_1_1709 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1467 ec70991_6921_1_1730) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3234 r n I ec_h0 A C (ec70991_6921_1_2731 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3377 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1697 ec70991_6921_1_1367) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3371 r n I ec_h0 A C (ec70991_6921_1_2423 I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3378 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1467 ec70991_6921_1_1730) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3375 r n I ec_h0 A C (ec70991_6921_1_2423 I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3382 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2108 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2167 ec70991_6921_1_2108) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2167 ec70991_6921_1_2108 Bool.false Bool.false (ec70991_6921_1_3364 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3384 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1258 ec70991_6921_1_1623) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3383 r n I ec_h0 A C (ec70991_6921_1_658 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3385 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_1709 I ec_h0 A C) ec70991_6921_1_1685 → @Eq.{1} Real (ec70991_6921_1_1709 I ec_h0 A C) (ec70991_6921_1_1676 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1973 ec70991_6921_1_1685) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2535 r n I ec_h0 A C (ec70991_6921_1_1676 I ec_h0 A C) (ec70991_6921_1_1709 I ec_h0 A C) ec70991_6921_1_1973 ec70991_6921_1_1685 (ec70991_6921_1_3373 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3387 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1969) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_1969 Bool.false (nat_lit 255) (ec70991_6921_1_3377 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3388 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_1994) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_1994 Bool.false (nat_lit 127) (ec70991_6921_1_3378 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3389 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1925) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_1925 Bool.false (nat_lit 255) (ec70991_6921_1_3384 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3394 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_936 I ec_h0) (ec70991_6921_1_820 I A C))) (Nat.add ec70991_6921_1_1498 ec70991_6921_1_1570) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3120 r n I ec_h0 A C (ec70991_6921_1_2996 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3395 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2034 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2006 ec70991_6921_1_2034) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2006 ec70991_6921_1_2034 Bool.false Bool.false (ec70991_6921_1_3388 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3398 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1694 ec70991_6921_1_1959) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3372 r n I ec_h0 A C (ec70991_6921_1_2607 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3399 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2021 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1934 ec70991_6921_1_2021) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_1934 ec70991_6921_1_2021 Bool.false Bool.false (ec70991_6921_1_3389 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3400 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1439 r I A C) (ec70991_6921_1_731 I A C (ec70991_6921_1_982 r I A C)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1604 ec70991_6921_1_2030) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2959 r n I ec_h0 A C (ec70991_6921_1_3168 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3402 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec70991_6921_1_33 n) (ec70991_6921_1_270 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1468 ec70991_6921_1_1581) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3172 r n I ec_h0 A C (ec70991_6921_1_2963 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3405 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_1474 I ec_h0 A C) ec70991_6921_1_1713 → @Eq.{1} Real (ec70991_6921_1_1474 I ec_h0 A C) (ec70991_6921_1_1425 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1957 ec70991_6921_1_1713) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2535 r n I ec_h0 A C (ec70991_6921_1_1425 I ec_h0 A C) (ec70991_6921_1_1474 I ec_h0 A C) ec70991_6921_1_1957 ec70991_6921_1_1713 (ec70991_6921_1_3394 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3407 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2115) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_2115 Bool.false (nat_lit 255) (ec70991_6921_1_3398 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3415 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2354 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2122 ec70991_6921_1_2354) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_2122 ec70991_6921_1_2354 Bool.false Bool.false (ec70991_6921_1_3407 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3419 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1670 ec70991_6921_1_1970) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3374 r n I ec_h0 A C (ec70991_6921_1_2654 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3424 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1647 ec70991_6921_1_1966) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3363 r n I ec_h0 A C (ec70991_6921_1_2691 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3425 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1604 ec70991_6921_1_2030) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3400 r n I ec_h0 A C ((ec70991_6921_1_1294 r I A C).2.2.2.2.2.2.2.2.2.2.1 ((ec70991_6921_1_1294 r I A C).1 (ec70991_6921_1_2593 r n I ec_h0 A ec_h1 C h) (ec70991_6921_1_2492 r n I ec_h0 A ec_h1 C h)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3430 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1708 ec70991_6921_1_1904) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3420 r n I ec_h0 A C (ec70991_6921_1_2498 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3431 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2114) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_2114 Bool.false (nat_lit 255) (ec70991_6921_1_3419 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3432 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1897 r I ec_h0 A C) (ec70991_6921_1_1881 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1977 ec70991_6921_1_1666) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3341 r n I ec_h0 A C (ec70991_6921_1_2787 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3433 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2005 ec70991_6921_1_1929) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3028 r n I ec_h0 A C (ec70991_6921_1_3180 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3438 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2112) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_2112 Bool.false (nat_lit 255) (ec70991_6921_1_3424 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3440 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2145) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_2145 Bool.false (nat_lit 255) (ec70991_6921_1_3425 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3442 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2098) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_2098 Bool.false (nat_lit 255) (ec70991_6921_1_3430 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3444 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) ec70991_6921_1_2349 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2196 ec70991_6921_1_2349) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2462 r n I ec_h0 A C ec70991_6921_1_2196 ec70991_6921_1_2349 Bool.false Bool.false (ec70991_6921_1_3433 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3451 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1709 I ec_h0 A C) (ec70991_6921_1_1676 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1973 ec70991_6921_1_1685) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3385 r n I ec_h0 A C (ec70991_6921_1_2719 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3452 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2116 ec70991_6921_1_2345) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_2116 ec70991_6921_1_2345 Bool.false Bool.false (ec70991_6921_1_3438 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3454 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2121 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2104 ec70991_6921_1_2121) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_2104 ec70991_6921_1_2121 Bool.false Bool.false (ec70991_6921_1_3442 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3455 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2364 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2151 ec70991_6921_1_2364) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2151 ec70991_6921_1_2364 Bool.false Bool.false (ec70991_6921_1_3440 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3458 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1324 ec70991_6921_1_1688) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3457 r n I ec_h0 A C (ec70991_6921_1_658 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3459 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_707 ec70991_6921_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1531 ec70991_6921_1_1457) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3092 r n I ec_h0 A C (ec70991_6921_1_3175 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3460 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1531 ec70991_6921_1_1457) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3459 r n I ec_h0 A C ec70991_6921_1_827

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3463 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_822 I A C) (ec70991_6921_1_398 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1611 ec70991_6921_1_1296) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3009 r n I ec_h0 A C (ec70991_6921_1_3243 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3464 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1611 ec70991_6921_1_1296) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3463 r n I ec_h0 A C (ec70991_6921_1_658 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3466 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_1474 I ec_h0 A C) (ec70991_6921_1_1425 I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1957 ec70991_6921_1_1713) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3405 r n I ec_h0 A C (ec70991_6921_1_2526 r n I ec_h0 A C ec70991_6921_1_1097 (ec70991_6921_1_1474 I ec_h0 A C) (ec70991_6921_1_2474 r n I ec_h0 A C) (ec70991_6921_1_2630 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3467 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_173 ec70991_6921_1_97)) (Nat.add ec70991_6921_1_1448 ec70991_6921_1_1537) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3227 r n I ec_h0 A C (ec70991_6921_1_3047 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3468 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_1958) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_1958 Bool.false (nat_lit 127) (ec70991_6921_1_3458 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3470 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 2815)) ec70991_6921_1_1919) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_1919 Bool.false (nat_lit 2815) (ec70991_6921_1_3460 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3471 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1923) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_1923 Bool.false (nat_lit 255) (ec70991_6921_1_3464 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3472 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_822 I A C) (ec70991_6921_1_24 r))) (Nat.add ec70991_6921_1_1305 ec70991_6921_1_1565) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3263 r n I ec_h0 A C (ec70991_6921_1_3023 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3474 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_707 ec70991_6921_1_91 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1564 ec70991_6921_1_1482) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3112 r n I ec_h0 A C (ec70991_6921_1_3193 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3475 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1564 ec70991_6921_1_1482) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3474 r n I ec_h0 A C ec70991_6921_1_827

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3477 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_91 ec70991_6921_1_1529 → @Eq.{1} Real ec70991_6921_1_91 ec70991_6921_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1924 ec70991_6921_1_1529) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2535 r n I ec_h0 A C ec70991_6921_1_461 ec70991_6921_1_91 ec70991_6921_1_1924 ec70991_6921_1_1529 (ec70991_6921_1_3467 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3480 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_1989 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1972 ec70991_6921_1_1989) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_1972 ec70991_6921_1_1989 Bool.false Bool.false (ec70991_6921_1_3468 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3481 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2220 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1933 ec70991_6921_1_2220) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_1933 ec70991_6921_1_2220 Bool.false Bool.false (ec70991_6921_1_3471 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3482 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1736 ec70991_6921_1_1997) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3448 r n I ec_h0 A C (ec70991_6921_1_2607 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3483 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2528 r n I ec_h0 A C) (ec70991_6921_1_981 r I A C) ec70991_6921_1_1723 → @Eq.{1} Real (ec70991_6921_1_981 r I A C) (ec70991_6921_1_897 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1905 ec70991_6921_1_1723) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2535 r n I ec_h0 A C (ec70991_6921_1_897 r I A C) (ec70991_6921_1_981 r I A C) ec70991_6921_1_1905 ec70991_6921_1_1723 (ec70991_6921_1_3472 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3484 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1942) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_1942 Bool.false (nat_lit 255) (ec70991_6921_1_3475 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3487 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_6921_1_707 (ec70991_6921_1_33 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1451 ec70991_6921_1_1475) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3196 r n I ec_h0 A C (ec70991_6921_1_3147 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3488 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_2156) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_2156 Bool.false (nat_lit 127) (ec70991_6921_1_3482 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3489 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1957 ec70991_6921_1_1713) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3466 r n I ec_h0 A C (ec70991_6921_1_2607 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3491 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_6921_1_765 ec70991_6921_1_163 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1366 ec70991_6921_1_1566) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3265 r n I ec_h0 A C (ec70991_6921_1_3067 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3492 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1366 ec70991_6921_1_1566) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3491 r n I ec_h0 A C ec70991_6921_1_490

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3493 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2093 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1955 ec70991_6921_1_2093) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_1955 ec70991_6921_1_2093 Bool.false Bool.false (ec70991_6921_1_3484 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3495 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2544 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_173 ec70991_6921_1_97)) (Nat.add ec70991_6921_1_1454 ec70991_6921_1_1574) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3291 r n I ec_h0 A C (ec70991_6921_1_3063 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3498 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2118) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_2118 Bool.false (nat_lit 255) (ec70991_6921_1_3489 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3499 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1977 ec70991_6921_1_1666) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3432 r n I ec_h0 A C (ec70991_6921_1_2691 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3500 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 10)) ec70991_6921_1_1917) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_1917 Bool.false (nat_lit 10) (ec70991_6921_1_3492 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3501 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2368 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2160 ec70991_6921_1_2368) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2160 ec70991_6921_1_2368 Bool.false Bool.false (ec70991_6921_1_3488 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3502 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1710 ec70991_6921_1_2012) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3436 r n I ec_h0 A C (ec70991_6921_1_2691 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3505 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1728 ec70991_6921_1_2001) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3450 r n I ec_h0 A C (ec70991_6921_1_2654 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3506 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1973 ec70991_6921_1_1685) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3451 r n I ec_h0 A C (ec70991_6921_1_2654 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3508 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_91 ec70991_6921_1_1554 → @Eq.{1} Real ec70991_6921_1_91 ec70991_6921_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1937 ec70991_6921_1_1554) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2545 r n I ec_h0 A C ec70991_6921_1_461 ec70991_6921_1_91 ec70991_6921_1_1937 ec70991_6921_1_1554 (ec70991_6921_1_3495 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3510 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1630 ec70991_6921_1_1932) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3462 r n I ec_h0 A C (ec70991_6921_1_2653 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3511 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2125) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_2125 Bool.false (nat_lit 255) (ec70991_6921_1_3499 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3513 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_6921_1_266 (ec70991_6921_1_936 I ec_h0) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1265 ec70991_6921_1_1494) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3286 r n I ec_h0 A C (ec70991_6921_1_3095 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3514 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_2154) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_2154 Bool.false (nat_lit 127) (ec70991_6921_1_3502 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3515 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2033 ec70991_6921_1_1792) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2915 r n I ec_h0 A C (ec70991_6921_1_3396 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3522 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2127) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_2127 Bool.false (nat_lit 255) (ec70991_6921_1_3506 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3523 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_2155) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_2155 Bool.false (nat_lit 127) (ec70991_6921_1_3505 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3525 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2097) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2513 r n I ec_h0 A C ec70991_6921_1_2097 Bool.false (nat_lit 255) (ec70991_6921_1_3510 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3526 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2039 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2137 ec70991_6921_1_2039) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2137 ec70991_6921_1_2039 Bool.false Bool.false (ec70991_6921_1_3511 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3529 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_6921_1_981 r I A C) (ec70991_6921_1_897 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1905 ec70991_6921_1_1723) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3483 r n I ec_h0 A C (ec70991_6921_1_2526 r n I ec_h0 A C ec70991_6921_1_1139 (ec70991_6921_1_981 r I A C) (ec70991_6921_1_2485 r n I ec_h0 A C) (ec70991_6921_1_2595 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3534 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2266 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2162 ec70991_6921_1_2266) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2162 ec70991_6921_1_2266 Bool.false Bool.false (ec70991_6921_1_3514 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3535 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2295 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2138 ec70991_6921_1_2295) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2138 ec70991_6921_1_2295 Bool.false Bool.false (ec70991_6921_1_3522 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3536 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2092 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2105 ec70991_6921_1_2092) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_2105 ec70991_6921_1_2092 Bool.false Bool.false (ec70991_6921_1_3525 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3538 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1905 ec70991_6921_1_1723) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3529 r n I ec_h0 A C (ec70991_6921_1_2498 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3539 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1750 ec70991_6921_1_1938) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3530 r n I ec_h0 A C (ec70991_6921_1_2498 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3542 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1265 ec70991_6921_1_1494) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3513 r n I ec_h0 A C (ec70991_6921_1_235 (ec70991_6921_1_899 I ec_h0) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec70991_6921_1_848 I ec_h0)).2 (ec70991_6921_1_2590 I ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3543 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_98 ec70991_6921_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1343 ec70991_6921_1_1429) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3250 r n I ec_h0 A C (ec70991_6921_1_3198 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3544 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1343 ec70991_6921_1_1429) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3543 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3547 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2102) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_2102 Bool.false (nat_lit 255) (ec70991_6921_1_3538 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3548 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_2120) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_2120 Bool.false (nat_lit 127) (ec70991_6921_1_3539 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3550 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_1871) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_1871 Bool.false (nat_lit 255) (ec70991_6921_1_3542 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3551 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 2815)) ec70991_6921_1_1857) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_1857 Bool.false (nat_lit 2815) (ec70991_6921_1_3544 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3554 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_1312 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1884 ec70991_6921_1_1312) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_1884 ec70991_6921_1_1312 Bool.false Bool.true (ec70991_6921_1_3550 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3555 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2161 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2131 ec70991_6921_1_2161) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2131 ec70991_6921_1_2161 Bool.false Bool.false (ec70991_6921_1_3548 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3556 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_1930 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1869 ec70991_6921_1_1930) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_1869 ec70991_6921_1_1930 Bool.false Bool.false (ec70991_6921_1_3551 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3558 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_98 ec70991_6921_1_699 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1456 ec70991_6921_1_1426) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3253 r n I ec_h0 A C (ec70991_6921_1_3247 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3559 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1456 ec70991_6921_1_1426) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3558 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3562 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_1880) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_1880 Bool.false (nat_lit 127) (ec70991_6921_1_3559 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3568 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_699 ec70991_6921_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1230 ec70991_6921_1_1329) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3304 r n I ec_h0 A C (ec70991_6921_1_3233 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3569 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1230 ec70991_6921_1_1329) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3568 r n I ec_h0 A C ec70991_6921_1_939

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3572 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2261 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1891 ec70991_6921_1_2261) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_1891 ec70991_6921_1_2261 Bool.false Bool.false (ec70991_6921_1_3562 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3573 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2048 ec70991_6921_1_2184) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2716 r n I ec_h0 A C (ec70991_6921_1_3515 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3574 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 9349)) ec70991_6921_1_1798) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_1798 Bool.false (nat_lit 9349) (ec70991_6921_1_3569 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3575 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1683 ec70991_6921_1_1978) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3546 r n I ec_h0 A C (ec70991_6921_1_2653 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3577 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_699 ec70991_6921_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1267 ec70991_6921_1_1453) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3344 r n I ec_h0 A C (ec70991_6921_1_3228 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3578 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2055 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1839 ec70991_6921_1_2055) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_1839 ec70991_6921_1_2055 Bool.false Bool.false (ec70991_6921_1_3574 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3579 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1267 ec70991_6921_1_1453) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3577 r n I ec_h0 A C ec70991_6921_1_939

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3580 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_6921_1_2136) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_2136 Bool.false (nat_lit 127) (ec70991_6921_1_3575 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3581 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 337)) ec70991_6921_1_1848) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_1848 Bool.false (nat_lit 337) (ec70991_6921_1_3579 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3582 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_1906 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2141 ec70991_6921_1_1906) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2141 ec70991_6921_1_1906 Bool.false Bool.false (ec70991_6921_1_3580 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3583 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1934 ec70991_6921_1_2021) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3399 r n I ec_h0 A C (ec70991_6921_1_3156 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3584 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2299 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2199 ec70991_6921_1_2299) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_2199 ec70991_6921_1_2299 Bool.false Bool.false (ec70991_6921_1_3583 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3585 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_91 ec70991_6921_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1924 ec70991_6921_1_1529) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3477 r n I ec_h0 A C (ec70991_6921_1_3074 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3586 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1924 ec70991_6921_1_1529) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3585 r n I ec_h0 A C ec70991_6921_1_478

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3587 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 2815)) ec70991_6921_1_2087) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2532 r n I ec_h0 A C ec70991_6921_1_2087 Bool.false (nat_lit 2815) (ec70991_6921_1_3586 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3588 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_1928 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2088 ec70991_6921_1_1928) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2088 ec70991_6921_1_1928 Bool.false Bool.false (ec70991_6921_1_3587 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3589 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2006 ec70991_6921_1_2034) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3395 r n I ec_h0 A C (ec70991_6921_1_3318 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3590 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_6921_1_91 ec70991_6921_1_461 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1937 ec70991_6921_1_1554) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3508 r n I ec_h0 A C (ec70991_6921_1_3088 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3591 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1937 ec70991_6921_1_1554) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3590 r n I ec_h0 A C ec70991_6921_1_478

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3592 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2007 ec70991_6921_1_1974) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3370 r n I ec_h0 A C (ec70991_6921_1_3387 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3593 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_6921_1_2090) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2550 r n I ec_h0 A C ec70991_6921_1_2090 Bool.false (nat_lit 255) (ec70991_6921_1_3591 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3598 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1990 ec70991_6921_1_1854) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3218 r n I ec_h0 A C (ec70991_6921_1_3486 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3604 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1839 ec70991_6921_1_2055) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3578 r n I ec_h0 A C (ec70991_6921_1_3091 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3605 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1972 ec70991_6921_1_1989) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3480 r n I ec_h0 A C (ec70991_6921_1_3381 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3607 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2104 ec70991_6921_1_2121) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3454 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3431 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3608 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1884 ec70991_6921_1_1312) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3554 r n I ec_h0 A C (ec70991_6921_1_3334 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3609 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2244 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2056 ec70991_6921_1_2244) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2056 ec70991_6921_1_2244 Bool.true Bool.false (ec70991_6921_1_3608 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3610 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2167 ec70991_6921_1_2108) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3382 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3547 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3615 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1344 ec70991_6921_1_1861) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3380 r n I ec_h0 A C (ec70991_6921_1_3581 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3617 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2051 ec70991_6921_1_2231) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3301 r n I ec_h0 A C (ec70991_6921_1_3589 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3620 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1869 ec70991_6921_1_1930) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3556 r n I ec_h0 A C (ec70991_6921_1_3470 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3621 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2366 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2373 ec70991_6921_1_2366) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2373 ec70991_6921_1_2366 Bool.false Bool.false (ec70991_6921_1_3617 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3622 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2196 ec70991_6921_1_2349) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3444 r n I ec_h0 A C (ec70991_6921_1_3573 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3623 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1961 ec70991_6921_1_2183) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3328 r n I ec_h0 A C (ec70991_6921_1_3598 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3624 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2131 ec70991_6921_1_2161) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3555 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3523 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3630 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1354 ec70991_6921_1_2193) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3342 r n I ec_h0 A C (ec70991_6921_1_3604 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3634 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2088 ec70991_6921_1_1928) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3588 r n I ec_h0 A C (ec70991_6921_1_3500 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3635 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1933 ec70991_6921_1_2220) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3481 r n I ec_h0 A C (ec70991_6921_1_3592 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3636 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2377 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2243 ec70991_6921_1_2377) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2243 ec70991_6921_1_2377 Bool.false Bool.false (ec70991_6921_1_3634 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3638 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2298 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2350 ec70991_6921_1_2298) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2350 ec70991_6921_1_2298 Bool.false Bool.false (ec70991_6921_1_3635 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3639 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1955 ec70991_6921_1_2093) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3493 r n I ec_h0 A C (ec70991_6921_1_3593 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3644 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2122 ec70991_6921_1_2354) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3415 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3607 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3646 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) ec70991_6921_1_2414 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2417 ec70991_6921_1_2414) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2516 r n I ec_h0 A C ec70991_6921_1_2417 ec70991_6921_1_2414 Bool.false Bool.false (ec70991_6921_1_3644 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3647 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2009 ec70991_6921_1_2166) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3319 r n I ec_h0 A C (ec70991_6921_1_3620 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3648 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2151 ec70991_6921_1_2364) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3455 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3610 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3649 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2410 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2429 ec70991_6921_1_2410) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2429 ec70991_6921_1_2410 Bool.false Bool.false (ec70991_6921_1_3648 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3652 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1948 ec70991_6921_1_2050) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3509 r n I ec_h0 A C (ec70991_6921_1_3615 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3654 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) ec70991_6921_1_2363 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2225 ec70991_6921_1_2363) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2553 r n I ec_h0 A C ec70991_6921_1_2225 ec70991_6921_1_2363 Bool.true Bool.false (ec70991_6921_1_3652 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3655 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2160 ec70991_6921_1_2368) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_3501 r n I ec_h0 A ec_h1 C h (ec70991_6921_1_3624 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3656 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2506 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2199 ec70991_6921_1_2299) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3584 r n I ec_h0 A C (ec70991_6921_1_3623 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3672 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_1891 ec70991_6921_1_2261) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3572 r n I ec_h0 A C (ec70991_6921_1_3639 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3675 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2056 ec70991_6921_1_2244) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3609 r n I ec_h0 A C (ec70991_6921_1_3630 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3676 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2447 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2380 ec70991_6921_1_2447) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2380 ec70991_6921_1_2447 Bool.true Bool.false (ec70991_6921_1_3675 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3680 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2350 ec70991_6921_1_2298) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3638 r n I ec_h0 A C (ec70991_6921_1_3647 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3686 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2373 ec70991_6921_1_2366) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3621 r n I ec_h0 A C (ec70991_6921_1_3672 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3708 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2380 ec70991_6921_1_2447) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_3676 r n I ec_h0 A C (ec70991_6921_1_3680 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3709 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) ec70991_6921_1_2571 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2528 r n I ec_h0 A C) (Nat.add ec70991_6921_1_2524 ec70991_6921_1_2571) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2533 r n I ec_h0 A C ec70991_6921_1_2524 ec70991_6921_1_2571 Bool.true Bool.false (ec70991_6921_1_3708 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3734 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2462 r n I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3735 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2457 r n I ec_h0 A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2463 r n I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3736 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero r :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_6921_1_735 r n I ec_h0 A ec_h1 C h

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3737 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), Not (@LE.le.{0} Real Real.instLE (ec70991_6921_1_1668 r I ec_h0 A C) (ec70991_6921_1_944 r I A C)) → @LT.lt.{0} Real Real.instLT (ec70991_6921_1_3722 r I A C) (ec70991_6921_1_3731 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : Not (@LE.le.{0} Real Real.instLE (ec70991_6921_1_1668 r I ec_h0 A C) (ec70991_6921_1_944 r I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec70991_6921_1_3731 r I ec_h0 A C) (ec70991_6921_1_3722 r I A C) h

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3757 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1552 I ec_h0)) (ec70991_6921_1_648 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_177 ec70991_6921_1_21) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_2270 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3762 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1233 I ec_h0) ec70991_6921_1_177 (ec70991_6921_1_1233 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1403 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3767 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) ec70991_6921_1_37 ec70991_6921_1_457 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_2147 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3771 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_339 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1767 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3775 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1552 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1552 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_177 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1636 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3776 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1552 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1552 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_177 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1634 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3778 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1233 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1233 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_177 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1405 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3780 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1233 I ec_h0) ec70991_6921_1_117 (ec70991_6921_1_983 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_2023 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3782 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1233 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1233 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_177 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1401 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3783 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1552 I ec_h0) ec70991_6921_1_21 (ec70991_6921_1_1005 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_2268 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3784 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_217 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1430 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3785 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70991_6921_1_217 (ec70991_6921_1_1252 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_217 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1432 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3786 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_339 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_1768 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3790 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec70991_6921_1_339 (ec70991_6921_1_1704 I ec_h0) ec70991_6921_1_143 (ec70991_6921_1_1176 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_2353 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3791 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_899 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_2590 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3792 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 (ec70991_6921_1_1233 I ec_h0)) ec70991_6921_1_155 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_177 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_2230 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3796 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2550 r n I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3797 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_6921_1_2544 r n I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_6921_1_2553 r n I ec_h0 A C

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

variable (P : ProbeParameters)

@[reducible] noncomputable def ec74239_1292_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614078674587999085190971392) ec74239_1292_1_40

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


