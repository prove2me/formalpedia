-- Prove2me | Definitions.hex_d2.hex_21.Def_OAIQ844VE132
-- name    : OAIQ844VE132
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:36:07.087685+00:00
-- url     : https://prove2.me/theorems/d2212455-f853-5eac-9ee1-739d8964f57e
-- title:
--   Definitions bundle OAIQ844VE132 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 443 declarations of OpenAI's Lean: 296 definitions and 147 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1002`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1006`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1008`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1013`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1019`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1020`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1022`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1026`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1030`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1032`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1035`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1036`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1038`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1040`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1043`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1051`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1058`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1061`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1062`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1063`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1072`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1086`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1093`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1094`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1142`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1169`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1172`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1188`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1191`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1195`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1205`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1206`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_1211` and 256 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_DerivativeIdealDescent`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/DerivativeIdealDescent.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE112`, `OAIQ844VE114`, `OAIQ844VE115`, `OAIQ844VE116` and `OAIQ844VE118` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE149`, `OAIQ844VE150`, `OAIQ844VE151`, `OAIQ844VE152`, `OAIQ844VE155` and `OAIQ844VE158`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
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
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_32.hex_5f.Def_OAIQ844VE112
import Definitions.hex_bb.hex_51.Def_OAIQ844VE114
import Definitions.hex_db.hex_d7.Def_OAIQ844VE115
import Definitions.hex_32.hex_6f.Def_OAIQ844VE116
import Definitions.hex_03.hex_27.Def_OAIQ844VE118

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_DerivativeIdealDescent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instAlgebraZTy _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent for the derivative ideal

The high-index projection argument from `OAI.NumberTheory.ABC.Zero` carries
through with certificates of ideal membership. For a determinant it suffices
to impose the index condition on one column.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime] [CharP K p]
variable {F f : WP σ s K} {e a : ℕ} {d r : ℝ} {k l : Fin s}

local notation "P[" k "]" => (p : ℝ) ^ Fin.val (k : Fin s)

theorem DerivativeCertificate.tangent (hf : DerivativeCertificate p F e d r f)
    (i : σ) (k : Fin s) (n : ℕ) :
    DerivativeCertificate p F e d (r - n * P[k]) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub, D_apply]
    simpa [Finsupp.weight_single, wt] using ih.derivative (Finsupp.single (i, k) 1)

/-- Kill one tangent component in slot k by forming a Wronskian with
respect to its p-th root in slot k-1. -/
theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf₀ : f ≠ 0) (hf : DerivativeCertificate p F e (a * P[k]) r f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p F e (jump a * P[k]) (r - a * P[l]) g ∧
      D p i k g = 0 ∧ ∀ j, D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf₀ (vanishD i k hf.deg)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det, hne', ?_, hz, ?_⟩
  · have hM (x y : Fin (n + 1)) : Deg (wt p) (a * P[k]) (M x y) :=
      degD' i l (degD' i k hf.deg _) _
    -- In column zero, only the lower derivatives reduce the index.
    have col (x : Fin (n + 1)) : DerivativeCertificate p F e (a * P[k]) (r - a * P[l]) (M x 0) :=
      (hf.tangent i l x.val).mono le_rfl (by gcongr; omega)
    refine (DerivativeCertificate.det hM 0 col).mono ?_ le_rfl
    rw [Fintype.card_fin, jump, Nat.cast_mul, mul_assoc]
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_109

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_109

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_160 :
    Nat :=
  ec76064_2162_1_154 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_190 :
    Nat :=
  ec76064_2162_1_155 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_219 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_180

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_226 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_203

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_229 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_204

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_234 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_165

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_239 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_165

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_250 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_180

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_260 :
    Nat :=
  ec76064_2162_1_219 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_280 :
    Nat :=
  ec76064_2162_1_234 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_299 :
    Nat :=
  ec76064_2162_1_250 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_324 :
    Nat :=
  ec76064_2162_1_239 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_347 :
    Nat :=
  Nat.mul (nat_lit 425) ec76064_2162_1_280

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_353 :
    Nat :=
  Nat.mul (nat_lit 425) ec76064_2162_1_324

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_358 :
    Nat :=
  ec76064_2162_1_234 ec76064_2162_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_384 :
    Nat :=
  Nat.mul (nat_lit 425) ec76064_2162_1_299

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_391 :
    Nat :=
  ec76064_2162_1_239 ec76064_2162_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_394 :
    Nat :=
  ec76064_2162_1_250 ec76064_2162_1_38

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_427 :
    Nat :=
  ec76064_2162_1_219 ec76064_2162_1_38

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_450 :
    Nat :=
  ec76064_2162_1_234 ec76064_2162_1_127

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_455 :
    Nat :=
  ec76064_2162_1_219 ec76064_2162_1_107

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_460 :
    Nat :=
  ec76064_2162_1_250 ec76064_2162_1_107

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_476 :
    Nat :=
  ec76064_2162_1_239 ec76064_2162_1_127

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_499 :
    Nat :=
  Nat.mul (nat_lit 16) ec76064_2162_1_450

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_518 :
    Nat :=
  Nat.mul (nat_lit 128) ec76064_2162_1_455

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_537 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_2162_1_460

omit [Fintype I] in
theorem ec76064_2162_1_681 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1982464) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1982464) ec76064_2162_1_109 (ec76064_2162_1_571 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982464) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1982464) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1982464) ec76064_2162_1_109 (ec76064_2162_1_571 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_109 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1982464) ec76064_2162_1_109 (ec76064_2162_1_571 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_696 :
    Nat :=
  Nat.add ec76064_2162_1_391 ec76064_2162_1_476

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_710 :
    Nat :=
  Nat.add ec76064_2162_1_353 ec76064_2162_1_499

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_713 :
    Nat :=
  Nat.add ec76064_2162_1_537 ec76064_2162_1_427

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_724 :
    Nat :=
  Nat.add ec76064_2162_1_384 ec76064_2162_1_518

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_735 :
    Nat :=
  ec76064_2162_1_83 ec76064_2162_1_696

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_759 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec76064_2162_1_724

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_760 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_713

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_878 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_860

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_879 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_860

omit [Fintype I] in
theorem ec76064_2162_1_880 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_766 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_766 d t :=
  ec76064_2162_1_303 ec76064_2162_1_766

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_886 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_870

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_889 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_870

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_896 :
    Nat :=
  ec76064_2162_1_879 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_897 :
    Nat :=
  ec76064_2162_1_878 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_898 :
    Nat :=
  ec76064_2162_1_886 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_901 :
    Nat :=
  ec76064_2162_1_889 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_918 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_919 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_921 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_75

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_923 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_896

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_924 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_75

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_926 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_898

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_933 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_108

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_934 :
    Nat :=
  Nat.add ec76064_2162_1_918 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_935 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_122

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_938 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_122

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_939 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_2162_1_921

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_942 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_108

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_945 :
    Nat :=
  Nat.mul (nat_lit 594) ec76064_2162_1_924

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_948 :
    Nat :=
  ec76064_2162_1_70 ec76064_2162_1_926

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_950 :
    Nat :=
  ec76064_2162_1_66 ec76064_2162_1_923

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_952 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_170

omit [Fintype I] in
theorem ec76064_2162_1_954 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R) ec76064_2162_1_203 (ec76064_2162_1_852 R) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R)

omit [Fintype I] in
theorem ec76064_2162_1_957 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_859 R) ec76064_2162_1_212 (ec76064_2162_1_859 R) :=
  fun (R : Real) ↦ ec76064_2162_1_271 (ec76064_2162_1_859 R)

omit [Fintype I] in
theorem ec76064_2162_1_960 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_854 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_854 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_178 d) :=
  fun (R : Real) ↦ ec76064_2162_1_311 (ec76064_2162_1_854 R)

omit [Fintype I] in
theorem ec76064_2162_1_962 :
    ∀ (M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_853 M) ec76064_2162_1_178 (ec76064_2162_1_853 M) :=
  fun (M : Real) ↦ ec76064_2162_1_331 (ec76064_2162_1_853 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_963 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_170

omit [Fintype I] in
theorem ec76064_2162_1_965 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1982472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1982472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R) d t :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R)

omit [Fintype I] in
theorem ec76064_2162_1_966 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_854 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_854 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_178 d) :=
  fun (R : Real) ↦ ec76064_2162_1_259 (ec76064_2162_1_854 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_968 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_172

omit [Fintype I] in
theorem ec76064_2162_1_970 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_859 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_859 R) d t :=
  fun (R : Real) ↦ ec76064_2162_1_300 (ec76064_2162_1_859 R)

omit [Fintype I] in
theorem ec76064_2162_1_971 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_854 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_854 R) d t :=
  fun (R : Real) ↦ ec76064_2162_1_303 (ec76064_2162_1_854 R)

omit [Fintype I] in
theorem ec76064_2162_1_976 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_854 R) ec76064_2162_1_178 (ec76064_2162_1_854 R) :=
  fun (R : Real) ↦ ec76064_2162_1_331 (ec76064_2162_1_854 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_978 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_172

omit [Fintype I] in
theorem ec76064_2162_1_980 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_859 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_859 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_212 d) :=
  fun (R : Real) ↦ ec76064_2162_1_307 (ec76064_2162_1_859 R)

omit [Fintype I] in
theorem ec76064_2162_1_981 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1982472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1982472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1982472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_203 d) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R)

omit [Fintype I] in
theorem ec76064_2162_1_985 :
    ∀ (M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_853 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_853 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_178 d) :=
  fun (M : Real) ↦ ec76064_2162_1_311 (ec76064_2162_1_853 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_986 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_2162_1_938

omit [Fintype I] in
theorem ec76064_2162_1_989 :
    ∀ (M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_853 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_853 M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_178 d) :=
  fun (M : Real) ↦ ec76064_2162_1_259 (ec76064_2162_1_853 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_991 :
    Nat :=
  Nat.mul (nat_lit 594) ec76064_2162_1_935

omit [Fintype I] in
theorem ec76064_2162_1_995 :
    ∀ (M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_853 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_853 M) d t :=
  fun (M : Real) ↦ ec76064_2162_1_303 (ec76064_2162_1_853 M)

omit [Fintype I] in
theorem ec76064_2162_1_998 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_961 R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_2162_1_961 R)

omit [Fintype I] in
theorem ec76064_2162_1_1000 :
    ∀ (M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_975 M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_975 M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_975 M) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_975 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1002 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_994

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1006 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_934

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1008 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_994

omit [Fintype I] in
theorem ec76064_2162_1_1009 :
    ∀ (M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_975 M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_2162_1_975 M)

omit [Fintype I] in
theorem ec76064_2162_1_1010 :
    ∀ (R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_961 R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_961 R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_961 R) (Nat.add k l) (Bool.or s t) :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_961 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1013 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_264

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1019 :
    Nat :=
  ec76064_2162_1_1008 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1020 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_264

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1022 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_316

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1026 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_316

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1030 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_389

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1032 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_389

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1035 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_381

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1036 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_381

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1038 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec76064_2162_1_1019

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1040 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_1019

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1043 :
    Nat :=
  ec76064_2162_1_1008 ec76064_2162_1_62

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1051 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_447

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1058 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_473

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1061 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_447

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1062 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_473

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1063 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_2162_1_1043

omit [Fintype I] in
theorem ec76064_2162_1_1069 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_928 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_928) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_296 d) :=
  ec76064_2162_1_408 ec76064_2162_1_928

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1072 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_531

omit [Fintype I] in
theorem ec76064_2162_1_1074 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_928 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_928) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_296 d) :=
  ec76064_2162_1_405 ec76064_2162_1_928

omit [Fintype I] in
theorem ec76064_2162_1_1078 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_180 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K)

omit [Fintype I] in
theorem ec76064_2162_1_1079 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_928 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_928 d t :=
  ec76064_2162_1_401 ec76064_2162_1_928

omit [Fintype I] in
theorem ec76064_2162_1_1083 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_928 ec76064_2162_1_296 ec76064_2162_1_928 :=
  ec76064_2162_1_393 ec76064_2162_1_928

omit [Fintype I] in
theorem ec76064_2162_1_1085 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K) ec76064_2162_1_180 (ec76064_2162_1_947 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1086 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_531

omit [Fintype I] in
theorem ec76064_2162_1_1089 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_180 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K)

omit [Fintype I] in
theorem ec76064_2162_1_1091 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 18208) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 18208) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 18208) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1093 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_504

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1094 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_504

omit [Fintype I] in
theorem ec76064_2162_1_1100 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1096 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1096 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_2162_1_1096

omit [Fintype I] in
theorem ec76064_2162_1_1101 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1075 K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1075 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_2162_1_1075 K)

omit [Fintype I] in
theorem ec76064_2162_1_1104 :
    ∀ (K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1075 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1075 K) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_1075 K)

omit [Fintype I] in
theorem ec76064_2162_1_1108 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1096 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1096 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_2162_1_1096

omit [Fintype I] in
theorem ec76064_2162_1_1110 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1075 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1075 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_1075 K)

omit [Fintype I] in
theorem ec76064_2162_1_1112 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1096 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1096 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1096 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_2162_1_1096

omit [Fintype I] in
theorem ec76064_2162_1_1120 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1096 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1096 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_2162_1_1096

omit [Fintype I] in
theorem ec76064_2162_1_1122 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1096 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1096 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1096 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_2162_1_1096

omit [Fintype I] in
theorem ec76064_2162_1_1125 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_1005 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_1005) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_163 d) :=
  ec76064_2162_1_329 ec76064_2162_1_1005

omit [Fintype I] in
theorem ec76064_2162_1_1126 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_1005 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_1005 d t :=
  ec76064_2162_1_261 ec76064_2162_1_1005

omit [Fintype I] in
theorem ec76064_2162_1_1127 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_1005 ec76064_2162_1_163 ec76064_2162_1_1005 :=
  ec76064_2162_1_263 ec76064_2162_1_1005

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1138 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_575

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1142 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_575

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1143 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_563

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1144 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_563

omit [Fintype I] in
theorem ec76064_2162_1_1146 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_1005 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_1005) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_163 d) :=
  ec76064_2162_1_253 ec76064_2162_1_1005

omit [Fintype I] in
theorem ec76064_2162_1_1155 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1123 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1123 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_2162_1_1123

omit [Fintype I] in
theorem ec76064_2162_1_1158 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1123 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1123 y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_2162_1_1123 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_2162_1_1123

omit [Fintype I] in
theorem ec76064_2162_1_1161 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1123 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_2162_1_1123 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_2162_1_1123

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1166 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_600

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1169 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_593

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1172 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_600

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1176 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_593

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1187 :
    Nat :=
  ec76064_2162_1_1002 ec76064_2162_1_464

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1188 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_626

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1191 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_638

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1192 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_638

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1195 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_626

omit [Fintype I] in
theorem ec76064_2162_1_1198 :
    ∀ (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 103022656) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 103022656) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 103022656) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R) d t :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 103022656) ec76064_2162_1_204 (ec76064_2162_1_1050 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1205 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_657

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1206 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_657

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1211 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_677

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1214 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_677

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1215 :
    Nat :=
  ec76064_2162_1_1002 ec76064_2162_1_532

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1220 :
    Nat :=
  ec76064_2162_1_1008 ec76064_2162_1_570

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1221 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_687

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1225 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_703

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1226 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_703

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1228 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_687

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1233 :
    Nat :=
  ec76064_2162_1_1008 ec76064_2162_1_592

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1234 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_720

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1235 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_720

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1237 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_2162_1_1226

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1238 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_707

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1239 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_2162_1_1228

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1240 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_707

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1241 :
    Nat :=
  ec76064_2162_1_1002 ec76064_2162_1_592

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1242 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_2162_1_1234

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1244 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_749

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1245 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_745

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1246 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_749

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1247 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_2162_1_1240

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1252 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_745

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1254 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_770

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1257 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_770

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1258 :
    Nat :=
  ec76064_2162_1_1008 ec76064_2162_1_653

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1259 :
    Nat :=
  ec76064_2162_1_1002 ec76064_2162_1_653

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1260 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_775

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1262 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_775

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1267 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_786

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1270 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_788

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1271 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_788

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1277 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_786

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1278 :
    Nat :=
  ec76064_2162_1_1008 ec76064_2162_1_706

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1279 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_822

omit [Fintype I] in
theorem ec76064_2162_1_1281 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_165 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1282 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_820

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1283 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_822

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1285 :
    Nat :=
  ec76064_2162_1_1002 ec76064_2162_1_706

omit [Fintype I] in
theorem ec76064_2162_1_1286 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K)

omit [Fintype I] in
theorem ec76064_2162_1_1287 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_165 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1288 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_820

omit [Fintype I] in
theorem ec76064_2162_1_1289 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K) ec76064_2162_1_165 (ec76064_2162_1_1231 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K)

omit [Fintype I] in
theorem ec76064_2162_1_1292 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1284 K) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1284 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_2162_1_1284 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1296 :
    Nat :=
  ec76064_2162_1_878 ec76064_2162_1_837

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1298 :
    Nat :=
  ec76064_2162_1_879 ec76064_2162_1_837

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1300 :
    Nat :=
  ec76064_2162_1_886 ec76064_2162_1_838

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1301 :
    Nat :=
  ec76064_2162_1_889 ec76064_2162_1_838

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1308 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_2162_1_1301

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1316 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_2162_1_1296

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1324 :
    Nat :=
  ec76064_2162_1_1008 ec76064_2162_1_784

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1328 :
    Nat :=
  ec76064_2162_1_1008 ec76064_2162_1_824

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1330 :
    Nat :=
  ec76064_2162_1_1002 ec76064_2162_1_824

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1336 :
    Nat :=
  ec76064_2162_1_1008 ec76064_2162_1_835

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1337 :
    Nat :=
  Nat.mul (nat_lit 65536) ec76064_2162_1_1330

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1339 :
    Nat :=
  Nat.add ec76064_2162_1_901 ec76064_2162_1_921

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1342 :
    Nat :=
  Nat.add ec76064_2162_1_897 ec76064_2162_1_938

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1349 :
    Nat :=
  ec76064_2162_1_70 ec76064_2162_1_1339

omit [Fintype I] in
theorem ec76064_2162_1_1351 :
    ∀ (M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_286 (ec76064_2162_1_1297 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_286 (ec76064_2162_1_1297 M) d t :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec76064_2162_1_286 (ec76064_2162_1_1297 M)

omit [Fintype I] in
theorem ec76064_2162_1_1352 :
    ∀ (M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_286 (ec76064_2162_1_1297 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_286 (ec76064_2162_1_1297 M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_286 d) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec76064_2162_1_286 (ec76064_2162_1_1297 M)

omit [Fintype I] in
theorem ec76064_2162_1_1356 :
    ∀ (M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1350 M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1350 M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1350 M) (Nat.add k l) (Bool.or s t) :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1350 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1359 :
    Nat :=
  ec76064_2162_1_66 ec76064_2162_1_1342

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1367 :
    Nat :=
  Nat.add ec76064_2162_1_919 ec76064_2162_1_986

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1369 :
    Nat :=
  Nat.add ec76064_2162_1_933 ec76064_2162_1_939

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1371 :
    Nat :=
  Nat.add ec76064_2162_1_978 ec76064_2162_1_939

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1373 :
    Nat :=
  ec76064_2162_1_1008 ec76064_2162_1_940

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1384 :
    Nat :=
  Nat.add ec76064_2162_1_963 ec76064_2162_1_986

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1392 :
    Nat :=
  Nat.add ec76064_2162_1_1022 ec76064_2162_1_986

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1394 :
    Nat :=
  Nat.add ec76064_2162_1_1051 ec76064_2162_1_939

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1413 :
    Nat :=
  Nat.add ec76064_2162_1_1030 ec76064_2162_1_1094

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1416 :
    Nat :=
  Nat.add ec76064_2162_1_1143 ec76064_2162_1_1020

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1418 :
    Nat :=
  Nat.add ec76064_2162_1_924 ec76064_2162_1_1225

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1419 :
    Nat :=
  Nat.add ec76064_2162_1_1142 ec76064_2162_1_1035

omit [Fintype I] in
theorem ec76064_2162_1_1420 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_766 ec76064_2162_1_125 ec76064_2162_1_617 :=
  ec76064_2162_1_880 ec76064_2162_1_125 ec76064_2162_1_89 ec76064_2162_1_617 ec76064_2162_1_877

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1424 :
    Nat :=
  Nat.add ec76064_2162_1_1062 ec76064_2162_1_1072

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1425 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1413

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1426 :
    Nat :=
  ec76064_2162_1_55 ec76064_2162_1_1416

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1429 :
    Nat :=
  Nat.add ec76064_2162_1_935 ec76064_2162_1_1221

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1434 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec76064_2162_1_1418

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1435 :
    Nat :=
  ec76064_2162_1_64 ec76064_2162_1_1419

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1436 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1424

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1438 :
    Nat :=
  Nat.add ec76064_2162_1_1192 ec76064_2162_1_1032

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1442 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1535)) ec76064_2162_1_1429

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1444 :
    Nat :=
  Nat.add ec76064_2162_1_1188 ec76064_2162_1_1058

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1447 :
    Nat :=
  Nat.add ec76064_2162_1_945 ec76064_2162_1_1247

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1448 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1438

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1451 :
    Nat :=
  Nat.add ec76064_2162_1_991 ec76064_2162_1_1242

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1454 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1444

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1455 :
    Nat :=
  ec76064_2162_1_2 ec76064_2162_1_1447

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1456 :
    Nat :=
  Nat.add ec76064_2162_1_1220 ec76064_2162_1_1063

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1460 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6)) ec76064_2162_1_1451

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1467 :
    Nat :=
  Nat.add ec76064_2162_1_1166 ec76064_2162_1_1205

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1468 :
    Nat :=
  Nat.add ec76064_2162_1_1169 ec76064_2162_1_1214

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1473 :
    Nat :=
  Nat.add ec76064_2162_1_968 ec76064_2162_1_1300

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1475 :
    Nat :=
  Nat.add ec76064_2162_1_1225 ec76064_2162_1_1191

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1476 :
    Nat :=
  Nat.add ec76064_2162_1_1221 ec76064_2162_1_1195

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1477 :
    Nat :=
  Nat.add ec76064_2162_1_1013 ec76064_2162_1_1300

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1478 :
    Nat :=
  Nat.add ec76064_2162_1_1026 ec76064_2162_1_1298

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1479 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1473

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1481 :
    Nat :=
  Nat.add ec76064_2162_1_1036 ec76064_2162_1_1298

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1483 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1475

omit [Fintype I] in
theorem ec76064_2162_1_1485 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_859 R)) R (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_212 ec76064_2162_1_114) :=
  fun (R : Real) ↦ ec76064_2162_1_980 R ec76064_2162_1_114 R (ec76064_2162_1_756 R) (ec76064_2162_1_957 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1486 :
    Nat :=
  ec76064_2162_1_55 ec76064_2162_1_1477

omit [Fintype I] in
theorem ec76064_2162_1_1487 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R) ec76064_2162_1_113 (ec76064_2162_1_763 R) :=
  fun (R : Real) ↦ ec76064_2162_1_965 R ec76064_2162_1_113 R (ec76064_2162_1_763 R) (ec76064_2162_1_954 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1489 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1476

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1490 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1478

omit [Fintype I] in
theorem ec76064_2162_1_1491 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_859 R) ec76064_2162_1_114 (ec76064_2162_1_756 R) :=
  fun (R : Real) ↦ ec76064_2162_1_970 R ec76064_2162_1_114 R (ec76064_2162_1_756 R) (ec76064_2162_1_957 R)

omit [Fintype I] in
theorem ec76064_2162_1_1493 :
    ∀ (M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_853 M) ec76064_2162_1_125 (ec76064_2162_1_569 M) :=
  fun (M : Real) ↦ ec76064_2162_1_995 M ec76064_2162_1_125 (ec76064_2162_1_490 M) (ec76064_2162_1_569 M) (ec76064_2162_1_962 M)

omit [Fintype I] in
theorem ec76064_2162_1_1495 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_854 R) ec76064_2162_1_125 (ec76064_2162_1_762 R) :=
  fun (R : Real) ↦ ec76064_2162_1_971 R ec76064_2162_1_125 R (ec76064_2162_1_762 R) (ec76064_2162_1_976 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1496 :
    Nat :=
  Nat.add ec76064_2162_1_1061 ec76064_2162_1_1300

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1498 :
    Nat :=
  Nat.add ec76064_2162_1_1215 ec76064_2162_1_1233

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1502 :
    Nat :=
  ec76064_2162_1_64 ec76064_2162_1_1481

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1503 :
    Nat :=
  Nat.add ec76064_2162_1_1324 ec76064_2162_1_1038

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1512 :
    Nat :=
  ec76064_2162_1_61 ec76064_2162_1_1498

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1514 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1496

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1515 :
    Nat :=
  Nat.add ec76064_2162_1_1239 ec76064_2162_1_1235

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1519 :
    Nat :=
  Nat.add ec76064_2162_1_1237 ec76064_2162_1_1238

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1531 :
    Nat :=
  Nat.add ec76064_2162_1_942 ec76064_2162_1_1371

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1533 :
    Nat :=
  Nat.add ec76064_2162_1_1246 ec76064_2162_1_1257

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1534 :
    Nat :=
  Nat.add ec76064_2162_1_1245 ec76064_2162_1_1262

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1537 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1531

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1541 :
    Nat :=
  Nat.add ec76064_2162_1_1260 ec76064_2162_1_1277

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1542 :
    Nat :=
  Nat.add ec76064_2162_1_1254 ec76064_2162_1_1271

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1543 :
    Nat :=
  Nat.add ec76064_2162_1_952 ec76064_2162_1_1392

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1549 :
    Nat :=
  Nat.add ec76064_2162_1_1258 ec76064_2162_1_1278

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1551 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1543

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1554 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1542

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1555 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1541

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1560 :
    Nat :=
  Nat.add ec76064_2162_1_1270 ec76064_2162_1_1282

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1561 :
    Nat :=
  Nat.add ec76064_2162_1_1267 ec76064_2162_1_1279

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1567 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1560

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1568 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1561

omit [Fintype I] in
theorem ec76064_2162_1_1569 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_928 ec76064_2162_1_207 ec76064_2162_1_774 :=
  ec76064_2162_1_1079 ec76064_2162_1_207 ec76064_2162_1_95 ec76064_2162_1_774 ec76064_2162_1_1083

omit [Fintype I] in
theorem ec76064_2162_1_1570 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R) d t :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1571 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1764) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1764) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1764) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_269 d) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1572 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1575 :
    ∀ (K b R : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_1573 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1576 :
    ∀ (K b R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1573 K b R) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1573 K b R) (Nat.add k l) Bool.false :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_1573 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1577 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K) ec76064_2162_1_107 (ec76064_2162_1_828 K) :=
  fun (K : Real) ↦ ec76064_2162_1_1091 K ec76064_2162_1_107 (ec76064_2162_1_15 K) (ec76064_2162_1_828 K) (ec76064_2162_1_1085 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1584 :
    Nat :=
  Nat.add ec76064_2162_1_1316 ec76064_2162_1_1288

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1585 :
    Nat :=
  Nat.add ec76064_2162_1_1187 ec76064_2162_1_1373

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1586 :
    Nat :=
  Nat.add ec76064_2162_1_1308 ec76064_2162_1_1283

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1587 :
    Nat :=
  Nat.add ec76064_2162_1_1211 ec76064_2162_1_1367

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1592 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1587

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1593 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1586

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1594 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1584

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1595 :
    Nat :=
  ec76064_2162_1_24 ec76064_2162_1_1585

omit [Fintype I] in
theorem ec76064_2162_1_1600 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_1005 ec76064_2162_1_140 ec76064_2162_1_618 :=
  ec76064_2162_1_1126 ec76064_2162_1_140 ec76064_2162_1_634 ec76064_2162_1_618 ec76064_2162_1_1127

omit [Fintype I] in
theorem ec76064_2162_1_1602 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_1566 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_1566 K b R) d t :=
  fun (K b R : Real) ↦ ec76064_2162_1_303 (ec76064_2162_1_1566 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1604 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_1566 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_1566 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_178 d) :=
  fun (K b R : Real) ↦ ec76064_2162_1_311 (ec76064_2162_1_1566 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1605 :
    ∀ (K b R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_1566 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_1566 K b R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_178 d) :=
  fun (K b R : Real) ↦ ec76064_2162_1_259 (ec76064_2162_1_1566 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1606 :
    Nat :=
  Nat.add ec76064_2162_1_1252 ec76064_2162_1_1369

omit [Fintype I] in
theorem ec76064_2162_1_1608 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_1566 K b R) ec76064_2162_1_178 (ec76064_2162_1_1566 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_331 (ec76064_2162_1_1566 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1611 :
    ∀ (K b R : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1607 K b R) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1607 K b R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1607 K b R) (Nat.add k l) (Bool.or s t) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1607 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1613 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1607 K b R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K b R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_2162_1_1607 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1614 :
    Nat :=
  Nat.add ec76064_2162_1_1206 ec76064_2162_1_1394

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1615 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1606

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1617 :
    Nat :=
  Nat.add ec76064_2162_1_1244 ec76064_2162_1_1384

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1621 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1614

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1622 :
    Nat :=
  Nat.add ec76064_2162_1_1460 ec76064_2162_1_950

omit [Fintype I] in
theorem ec76064_2162_1_1624 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 ec76064_2162_1_766 ec76064_2162_1_29 ec76064_2162_1_297 :=
  ec76064_2162_1_880 ec76064_2162_1_29 ec76064_2162_1_150 ec76064_2162_1_297 ec76064_2162_1_1420

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1625 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1617

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1626 :
    Nat :=
  Nat.add ec76064_2162_1_1328 ec76064_2162_1_1336

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1640 :
    Nat :=
  Nat.add ec76064_2162_1_1093 ec76064_2162_1_1467

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1641 :
    Nat :=
  Nat.add ec76064_2162_1_1086 ec76064_2162_1_1468

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1643 :
    Nat :=
  Nat.add ec76064_2162_1_1514 ec76064_2162_1_948

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1644 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1640

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1645 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1641

omit [Fintype I] in
theorem ec76064_2162_1_1656 :
    ∀ (M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_853 M) ec76064_2162_1_29 ec76064_2162_1_410 :=
  fun (M : Real) ↦ ec76064_2162_1_995 M ec76064_2162_1_29 M ec76064_2162_1_410 (ec76064_2162_1_1493 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1657 :
    Nat :=
  Nat.add ec76064_2162_1_1519 ec76064_2162_1_1144

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1658 :
    Nat :=
  Nat.add ec76064_2162_1_1515 ec76064_2162_1_1138

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1661 :
    Nat :=
  Nat.add ec76064_2162_1_1285 ec76064_2162_1_1456

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1662 :
    Nat :=
  ec76064_2162_1_55 ec76064_2162_1_1657

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1663 :
    Nat :=
  ec76064_2162_1_64 ec76064_2162_1_1658

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1666 :
    Nat :=
  ec76064_2162_1_61 ec76064_2162_1_1661

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1669 :
    Nat :=
  Nat.add ec76064_2162_1_1172 ec76064_2162_1_1534

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1670 :
    Nat :=
  Nat.add ec76064_2162_1_1176 ec76064_2162_1_1533

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1671 :
    Nat :=
  ec76064_2162_1_40 ec76064_2162_1_1669

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1672 :
    Nat :=
  ec76064_2162_1_32 ec76064_2162_1_1670

omit [Fintype I] in
theorem ec76064_2162_1_1673 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_859 R) ec76064_2162_1_46 ec76064_2162_1_351 :=
  fun (R : Real) ↦ ec76064_2162_1_970 R ec76064_2162_1_46 (ec76064_2162_1_491 R) ec76064_2162_1_351 (ec76064_2162_1_1491 R)

omit [Fintype I] in
theorem ec76064_2162_1_1674 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_854 R) ec76064_2162_1_29 ec76064_2162_1_410 :=
  fun (R : Real) ↦ ec76064_2162_1_971 R ec76064_2162_1_29 (ec76064_2162_1_491 R) ec76064_2162_1_410 (ec76064_2162_1_1495 R)

omit [Fintype I] in
theorem ec76064_2162_1_1675 :
    ∀ (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R) ec76064_2162_1_48 ec76064_2162_1_383 :=
  fun (R : Real) ↦ ec76064_2162_1_965 R ec76064_2162_1_48 (ec76064_2162_1_491 R) ec76064_2162_1_383 (ec76064_2162_1_1487 R)

omit [Fintype I] in
theorem ec76064_2162_1_1679 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K) ec76064_2162_1_127 (ec76064_2162_1_866 K) :=
  fun (K : Real) ↦ ec76064_2162_1_1286 K ec76064_2162_1_127 (ec76064_2162_1_613 K) (ec76064_2162_1_866 K) (ec76064_2162_1_1289 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1682 :
    Nat :=
  Nat.add ec76064_2162_1_1241 ec76064_2162_1_1549

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1685 :
    Nat :=
  ec76064_2162_1_61 ec76064_2162_1_1682

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1686 :
    Nat :=
  Nat.add ec76064_2162_1_1337 ec76064_2162_1_1503

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1690 :
    Nat :=
  ec76064_2162_1_51 ec76064_2162_1_1686

omit [Fintype I] in
theorem ec76064_2162_1_1692 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1693 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M) d t :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1694 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_275 d) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1695 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_275 d) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1700 :
    ∀ (K b R M : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1696 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1696 K b R M) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_1696 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1708 :
    Nat :=
  Nat.add ec76064_2162_1_1434 ec76064_2162_1_1455

omit [Fintype I] in
theorem ec76064_2162_1_1711 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec76064_2162_1_163 ec76064_2162_1_1005 ec76064_2162_1_58 ec76064_2162_1_390 :=
  ec76064_2162_1_1126 ec76064_2162_1_58 ec76064_2162_1_88 ec76064_2162_1_390 ec76064_2162_1_1600

omit [Fintype I] in
theorem ec76064_2162_1_1713 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_928 ec76064_2162_1_141 ec76064_2162_1_604 :=
  ec76064_2162_1_1079 ec76064_2162_1_141 ec76064_2162_1_88 ec76064_2162_1_604 ec76064_2162_1_1569

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1714 :
    Nat :=
  Nat.add ec76064_2162_1_1359 ec76064_2162_1_1554

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1716 :
    Nat :=
  Nat.add ec76064_2162_1_1259 ec76064_2162_1_1626

omit [Fintype I] in
theorem ec76064_2162_1_1717 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 18208) ec76064_2162_1_180 (ec76064_2162_1_947 K) ec76064_2162_1_38 ec76064_2162_1_355 :=
  fun (K : Real) ↦ ec76064_2162_1_1091 K ec76064_2162_1_38 (ec76064_2162_1_613 K) ec76064_2162_1_355 (ec76064_2162_1_1577 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1719 :
    Nat :=
  ec76064_2162_1_61 ec76064_2162_1_1716

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1720 :
    Nat :=
  Nat.add ec76064_2162_1_1489 ec76064_2162_1_1442

omit [Fintype I] in
theorem ec76064_2162_1_1732 :
    ∀ (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1982472) ec76064_2162_1_203 (ec76064_2162_1_852 R)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_203 (nat_lit 1)) :=
  fun (R : Real) ↦ ec76064_2162_1_981 R (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1982472)) (ec76064_2162_1_1675 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1734 :
    Nat :=
  Nat.add ec76064_2162_1_1593 ec76064_2162_1_1426

omit [Fintype I] in
theorem ec76064_2162_1_1743 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1744 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_294 d) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1746 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) d t :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1748 :
    ∀ (K b R M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1742 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1742 K b R M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1742 K b R M) (Nat.add k l) (Bool.or s t) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1742 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1749 :
    ∀ (K b R M x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1742 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1742 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_2162_1_1742 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1752 :
    Nat :=
  Nat.add ec76064_2162_1_1006 ec76064_2162_1_1714

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1753 :
    Nat :=
  Nat.add ec76064_2162_1_1425 ec76064_2162_1_1644

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1754 :
    Nat :=
  Nat.add ec76064_2162_1_1436 ec76064_2162_1_1645

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1756 :
    Nat :=
  Nat.add ec76064_2162_1_1555 ec76064_2162_1_1568

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1757 :
    Nat :=
  Nat.add ec76064_2162_1_1592 ec76064_2162_1_1551

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1759 :
    Nat :=
  Nat.add ec76064_2162_1_1621 ec76064_2162_1_1537

omit [Fintype I] in
theorem ec76064_2162_1_1760 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_928 ec76064_2162_1_49 ec76064_2162_1_369 :=
  ec76064_2162_1_1079 ec76064_2162_1_49 ec76064_2162_1_91 ec76064_2162_1_369 ec76064_2162_1_1713

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1762 :
    Nat :=
  Nat.add ec76064_2162_1_1567 ec76064_2162_1_1594

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1765 :
    Nat :=
  Nat.add ec76064_2162_1_1454 ec76064_2162_1_1663

omit [Fintype I] in
theorem ec76064_2162_1_1779 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_165 (ec76064_2162_1_1231 K) ec76064_2162_1_18 ec76064_2162_1_400 :=
  fun (K : Real) ↦ ec76064_2162_1_1286 K ec76064_2162_1_18 (ec76064_2162_1_660 K) ec76064_2162_1_400 (ec76064_2162_1_1679 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1780 :
    Nat :=
  Nat.add ec76064_2162_1_1662 ec76064_2162_1_1483

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1782 :
    Nat :=
  Nat.add ec76064_2162_1_1671 ec76064_2162_1_1479

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1784 :
    Nat :=
  Nat.add ec76064_2162_1_1672 ec76064_2162_1_1490

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1790 :
    Nat :=
  Nat.add ec76064_2162_1_1512 ec76064_2162_1_1685

omit [Fintype I] in
theorem ec76064_2162_1_1792 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec76064_2162_1_296 ec76064_2162_1_928) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_150) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_296 (nat_lit 1)) :=
  ec76064_2162_1_1074 (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec76064_2162_1_1760

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1799 :
    Nat :=
  Nat.add ec76064_2162_1_1349 ec76064_2162_1_1756

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1813 :
    Nat :=
  Nat.add ec76064_2162_1_1486 ec76064_2162_1_1753

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1815 :
    Nat :=
  Nat.add ec76064_2162_1_1502 ec76064_2162_1_1754

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1816 :
    Nat :=
  Nat.add ec76064_2162_1_1435 ec76064_2162_1_1765

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1818 :
    Nat :=
  Nat.add ec76064_2162_1_1719 ec76064_2162_1_1666

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1819 :
    Nat :=
  Nat.add ec76064_2162_1_1448 ec76064_2162_1_1780

omit [Fintype I] in
theorem ec76064_2162_1_1820 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R) ec76064_2162_1_167 (ec76064_2162_1_1452 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1570 K b R ec76064_2162_1_167 (ec76064_2162_1_540 R) (ec76064_2162_1_1452 K b R) (ec76064_2162_1_1572 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1822 :
    Nat :=
  Nat.add ec76064_2162_1_1622 ec76064_2162_1_1752

omit [Fintype I] in
theorem ec76064_2162_1_1824 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_1566 K b R) ec76064_2162_1_125 (ec76064_2162_1_1383 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1602 K b R ec76064_2162_1_125 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1383 K b R) (ec76064_2162_1_1608 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1825 :
    Nat :=
  Nat.add ec76064_2162_1_1615 ec76064_2162_1_1759

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1826 :
    Nat :=
  Nat.add ec76064_2162_1_1625 ec76064_2162_1_1757

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1835 :
    Nat :=
  Nat.add ec76064_2162_1_1595 ec76064_2162_1_1790

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1843 :
    Nat :=
  Nat.add ec76064_2162_1_1643 ec76064_2162_1_1799

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1854 :
    Nat :=
  Nat.add ec76064_2162_1_1708 ec76064_2162_1_1813

omit [Fintype I] in
theorem ec76064_2162_1_1855 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M) ec76064_2162_1_165 (ec76064_2162_1_1509 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1693 K b R M ec76064_2162_1_165 (ec76064_2162_1_1276 K b R) (ec76064_2162_1_1509 K b R M) (ec76064_2162_1_1692 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1856 :
    Nat :=
  Nat.add ec76064_2162_1_1690 ec76064_2162_1_1818

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1857 :
    Nat :=
  Nat.add ec76064_2162_1_1720 ec76064_2162_1_1815

omit [Fintype I] in
theorem ec76064_2162_1_1874 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R) ec76064_2162_1_117 (ec76064_2162_1_1358 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1570 K b R ec76064_2162_1_117 ec76064_2162_1_634 (ec76064_2162_1_1358 K b R) (ec76064_2162_1_1820 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1875 :
    Nat :=
  Nat.add ec76064_2162_1_1734 ec76064_2162_1_1819

omit [Fintype I] in
theorem ec76064_2162_1_1878 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec76064_2162_1_178 (ec76064_2162_1_1566 K b R) ec76064_2162_1_29 (ec76064_2162_1_1294 K b R) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1602 K b R ec76064_2162_1_29 (ec76064_2162_1_491 R) (ec76064_2162_1_1294 K b R) (ec76064_2162_1_1824 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1882 :
    Nat :=
  Nat.add ec76064_2162_1_1762 ec76064_2162_1_1816

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1891 :
    Nat :=
  Nat.add ec76064_2162_1_1782 ec76064_2162_1_1825

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1892 :
    Nat :=
  Nat.add ec76064_2162_1_1784 ec76064_2162_1_1826

omit [Fintype I] in
theorem ec76064_2162_1_1894 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) ec76064_2162_1_205 (ec76064_2162_1_1715 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1746 K b R M ec76064_2162_1_205 (ec76064_2162_1_660 K) (ec76064_2162_1_1715 K b R M) (ec76064_2162_1_1743 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1905 :
    ∀ (K b R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R) ec76064_2162_1_4 ec76064_2162_1_413 :=
  fun (K b R : Real) ↦ ec76064_2162_1_1570 K b R ec76064_2162_1_4 (ec76064_2162_1_1276 K b R) ec76064_2162_1_413 (ec76064_2162_1_1874 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1906 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_870 d) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1908 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_870 d) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1909 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40368) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40368) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40368) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M) d t :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1910 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1912 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1907 K b R M) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add k l) Bool.false :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_1907 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1918 :
    ∀ (K b R M : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_1907 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1919 :
    ∀ (K b R M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add k l) (Bool.or s t) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1907 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1920 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) d t :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1921 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_860 d) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1922 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1923 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 91632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 91632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 91632) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_860 d) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1927 :
    ∀ (K b R M : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_2162_1_1924 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1929 :
    ∀ (K b R M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add k l) (Bool.or s t) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_2162_1_1924 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1933 :
    ∀ (K b R M x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add k l) Bool.false :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_1924 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1935 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M) ec76064_2162_1_127 (ec76064_2162_1_781 M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1693 K b R M ec76064_2162_1_127 (ec76064_2162_1_1379 K b R M) (ec76064_2162_1_781 M) (ec76064_2162_1_1855 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1945 :
    Nat :=
  Nat.add ec76064_2162_1_1822 ec76064_2162_1_1882

omit [Fintype I] in
theorem ec76064_2162_1_1950 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M) ec76064_2162_1_18 (ec76064_2162_1_624 M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1693 K b R M ec76064_2162_1_18 ec76064_2162_1_150 (ec76064_2162_1_624 M) (ec76064_2162_1_1935 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1951 :
    Nat :=
  Nat.add ec76064_2162_1_1843 ec76064_2162_1_1875

omit [Fintype I] in
theorem ec76064_2162_1_1953 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) ec76064_2162_1_126 (ec76064_2162_1_1528 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1746 K b R M ec76064_2162_1_126 (ec76064_2162_1_1379 K b R M) (ec76064_2162_1_1528 K b R M) (ec76064_2162_1_1894 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1970 :
    Nat :=
  Nat.add ec76064_2162_1_1854 ec76064_2162_1_1891

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1971 :
    Nat :=
  Nat.add ec76064_2162_1_1857 ec76064_2162_1_1892

omit [Fintype I] in
theorem ec76064_2162_1_1977 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) ec76064_2162_1_16 ec76064_2162_1_377 :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1746 K b R M ec76064_2162_1_16 (ec76064_2162_1_1465 K b R M) ec76064_2162_1_377 (ec76064_2162_1_1953 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1979 :
    ∀ (M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_490 M) :=
  fun (M : Real) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) ↦ ec76064_2162_1_308 (ec76064_2162_1_853 M) (ec76064_2162_1_497 ec76064_2162_1_984) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_490 M) (nat_lit 0) ec76064_2162_1_452 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_2162_1_975 M)) (ec76064_2162_1_985 M ec76064_2162_1_125 (ec76064_2162_1_490 M) (ec76064_2162_1_569 M) (ec76064_2162_1_962 M)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec76064_2162_1_1000 M ec76064_2162_1_486 ec76064_2162_1_984 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_975 M) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero M (nat_lit 0) ec76064_2162_1_421 (ec76064_2162_1_1009 M) (ec76064_2162_1_989 M ec76064_2162_1_29 M ec76064_2162_1_410 (ec76064_2162_1_1493 M)) hM) (ec76064_2162_1_1000 M ec76064_2162_1_404 ec76064_2162_1_812 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_975 M) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 (nat_lit 0) ec76064_2162_1_272 (ec76064_2162_1_1009 M) (ec76064_2162_1_989 M (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_2162_1_1656 M)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_2162_1_975 M) (ec76064_2162_1_246 M) (ec76064_2162_1_490 M) ec76064_2162_1_625 ec76064_2162_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_2162_1_975 M) M ec76064_2162_1_150 ec76064_2162_1_349 ec76064_2162_1_309 (ec76064_2162_1_985 M ec76064_2162_1_29 M ec76064_2162_1_410 (ec76064_2162_1_1493 M)) (ec76064_2162_1_985 M (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_2162_1_1656 M))) (ec76064_2162_1_989 M ec76064_2162_1_125 (ec76064_2162_1_490 M) (ec76064_2162_1_569 M) (ec76064_2162_1_962 M)) (ec76064_2162_1_241 M))))

omit [Fintype I] in
theorem ec76064_2162_1_1981 :
    ∀ (R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_491 R) :=
  fun (R : Real) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) ↦ ec76064_2162_1_308 (ec76064_2162_1_854 R) (ec76064_2162_1_541 ec76064_2162_1_958) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_491 R) (nat_lit 0) ec76064_2162_1_349 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_2162_1_961 R)) (ec76064_2162_1_960 R ec76064_2162_1_29 (ec76064_2162_1_491 R) ec76064_2162_1_410 (ec76064_2162_1_1495 R)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec76064_2162_1_1010 R ec76064_2162_1_522 ec76064_2162_1_958 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_961 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero R (nat_lit 0) ec76064_2162_1_461 (ec76064_2162_1_998 R) (ec76064_2162_1_966 R ec76064_2162_1_125 R (ec76064_2162_1_762 R) (ec76064_2162_1_976 R)) hR) (ec76064_2162_1_1010 R ec76064_2162_1_404 ec76064_2162_1_804 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_961 R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 (nat_lit 0) ec76064_2162_1_272 (ec76064_2162_1_998 R) (ec76064_2162_1_966 R (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_2162_1_1674 R)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_2162_1_961 R) (ec76064_2162_1_252 R) (ec76064_2162_1_491 R) ec76064_2162_1_654 ec76064_2162_1_421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_2162_1_961 R) R ec76064_2162_1_150 ec76064_2162_1_452 ec76064_2162_1_309 (ec76064_2162_1_960 R ec76064_2162_1_125 R (ec76064_2162_1_762 R) (ec76064_2162_1_976 R)) (ec76064_2162_1_960 R (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_2162_1_1674 R))) (ec76064_2162_1_966 R ec76064_2162_1_29 (ec76064_2162_1_491 R) ec76064_2162_1_410 (ec76064_2162_1_1495 R)) (ec76064_2162_1_222 R))))

omit [Fintype I] in
theorem ec76064_2162_1_1990 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M)) (ec76064_2162_1_15 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_870 ec76064_2162_1_838) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1906 K b R M ec76064_2162_1_838 (ec76064_2162_1_15 K) (ec76064_2162_1_1897 K b R M) (ec76064_2162_1_1910 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1991 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M) ec76064_2162_1_838 (ec76064_2162_1_1897 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1909 K b R M ec76064_2162_1_838 (ec76064_2162_1_15 K) (ec76064_2162_1_1897 K b R M) (ec76064_2162_1_1910 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1992 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_837 (ec76064_2162_1_1898 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_837 (ec76064_2162_1_15 K) (ec76064_2162_1_1898 K b R M) (ec76064_2162_1_1922 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1993 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) (ec76064_2162_1_15 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_860 ec76064_2162_1_837) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1921 K b R M ec76064_2162_1_837 (ec76064_2162_1_15 K) (ec76064_2162_1_1898 K b R M) (ec76064_2162_1_1922 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2011 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40368) ec76064_2162_1_870 (ec76064_2162_1_1903 K b R M) ec76064_2162_1_822 (ec76064_2162_1_1895 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1909 K b R M ec76064_2162_1_822 (ec76064_2162_1_613 K) (ec76064_2162_1_1895 K b R M) (ec76064_2162_1_1991 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2012 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_820 (ec76064_2162_1_1896 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_820 (ec76064_2162_1_613 K) (ec76064_2162_1_1896 K b R M) (ec76064_2162_1_1992 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2018 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_788 (ec76064_2162_1_1888 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_788 (ec76064_2162_1_660 K) (ec76064_2162_1_1888 K b R M) (ec76064_2162_1_2012 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2024 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_770 (ec76064_2162_1_1877 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_770 (ec76064_2162_1_827 K) (ec76064_2162_1_1877 K b R M) (ec76064_2162_1_2018 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2025 :
    ∀ (K b R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_1255 K b R) :=
  fun (K b R : Real) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) ↦ ec76064_2162_1_308 (ec76064_2162_1_1566 K b R) (ec76064_2162_1_541 ec76064_2162_1_1012) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_1255 K b R) (nat_lit 0) ec76064_2162_1_309 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec76064_2162_1_1607 K b R)) (ec76064_2162_1_1604 K b R (nat_lit 1) (ec76064_2162_1_1255 K b R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_2162_1_1878 K b R)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec76064_2162_1_1611 K b R ec76064_2162_1_522 ec76064_2162_1_1012 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_1607 K b R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_1029 K b R) (nat_lit 0) ec76064_2162_1_461 (ec76064_2162_1_1613 K b R) (ec76064_2162_1_1605 K b R ec76064_2162_1_125 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1383 K b R) (ec76064_2162_1_1608 K b R)) (@mul_nonneg.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring) R (ec76064_2162_1_915 K b) Real.instPreorder ec76064_2162_1_121 hR (@LT.lt.le.{0} Real Real.instPreorder ec76064_2162_1_152 (ec76064_2162_1_915 K b) (Real.exp_pos (ec76064_2162_1_899 K b))))) (ec76064_2162_1_1611 K b R ec76064_2162_1_486 ec76064_2162_1_823 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_1607 K b R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_491 R) (nat_lit 0) ec76064_2162_1_421 (ec76064_2162_1_1613 K b R) (ec76064_2162_1_1605 K b R ec76064_2162_1_29 (ec76064_2162_1_491 R) (ec76064_2162_1_1294 K b R) (ec76064_2162_1_1824 K b R)) (ec76064_2162_1_1981 R hR)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_2162_1_1607 K b R) (ec76064_2162_1_1227 K b R) (ec76064_2162_1_1255 K b R) ec76064_2162_1_686 ec76064_2162_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_2162_1_1607 K b R) (ec76064_2162_1_1029 K b R) (ec76064_2162_1_491 R) ec76064_2162_1_452 ec76064_2162_1_349 (ec76064_2162_1_1604 K b R ec76064_2162_1_125 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_1383 K b R) (ec76064_2162_1_1608 K b R)) (ec76064_2162_1_1604 K b R ec76064_2162_1_29 (ec76064_2162_1_491 R) (ec76064_2162_1_1294 K b R) (ec76064_2162_1_1824 K b R))) (ec76064_2162_1_1605 K b R (nat_lit 1) (ec76064_2162_1_1255 K b R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec76064_2162_1_1878 K b R)) (ec76064_2162_1_1218 K b R))))

omit [Fintype I] in
theorem ec76064_2162_1_2033 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_749 (ec76064_2162_1_1850 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_749 (ec76064_2162_1_1276 K b R) (ec76064_2162_1_1850 K b R M) (ec76064_2162_1_2024 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2042 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R)) :=
  fun (K b R M : Real) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) ↦ (ec76064_2162_1_1346 K b R M).1 (ec76064_2162_1_1979 M hM) (ec76064_2162_1_2025 K b R hR)

omit [Fintype I] in
theorem ec76064_2162_1_2045 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_490 M) (ec76064_2162_1_1255 K b R))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_490 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1255 K b R))) :=
  fun (K b R M : Real) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) ↦ (ec76064_2162_1_1346 K b R M).2.2.2.2.2.2.2.2.2.2.1 (ec76064_2162_1_2042 K b R M hR hM)

omit [Fintype I] in
theorem ec76064_2162_1_2070 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_720 (ec76064_2162_1_1846 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_720 ec76064_2162_1_88 (ec76064_2162_1_1846 K b R M) (ec76064_2162_1_2033 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2105 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_687 (ec76064_2162_1_1841 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_687 ec76064_2162_1_91 (ec76064_2162_1_1841 K b R M) (ec76064_2162_1_2070 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2133 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_677 (ec76064_2162_1_1836 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_677 (ec76064_2162_1_546 M) (ec76064_2162_1_1836 K b R M) (ec76064_2162_1_2105 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2166 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_626 (ec76064_2162_1_1828 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_626 ec76064_2162_1_89 (ec76064_2162_1_1828 K b R M) (ec76064_2162_1_2133 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2204 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_593 (ec76064_2162_1_1789 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_593 (ec76064_2162_1_1437 K b R) (ec76064_2162_1_1789 K b R M) (ec76064_2162_1_2166 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2227 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_575 (ec76064_2162_1_1781 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_575 ec76064_2162_1_95 (ec76064_2162_1_1781 K b R M) (ec76064_2162_1_2204 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2243 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_531 (ec76064_2162_1_1638 R) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_531 (ec76064_2162_1_1511 K b R M) (ec76064_2162_1_1638 R) (ec76064_2162_1_2227 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2259 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M) ec76064_2162_1_473 (ec76064_2162_1_1471 R) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1920 K b R M ec76064_2162_1_473 ec76064_2162_1_834 (ec76064_2162_1_1471 R) (ec76064_2162_1_2243 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2276 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_860 ec76064_2162_1_381) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1923 K b R M ec76064_2162_1_381 ec76064_2162_1_640 (ec76064_2162_1_1368 R) (ec76064_2162_1_2259 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2290 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (ec76064_2162_1_15 K) ec76064_2162_1_1298 → @LE.le.{0} Real Real.instLE ec76064_2162_1_640 (ec76064_2162_1_15 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1036 ec76064_2162_1_1298) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1933 K b R M ec76064_2162_1_640 (ec76064_2162_1_15 K) ec76064_2162_1_1036 ec76064_2162_1_1298 (ec76064_2162_1_2276 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2326 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE ec76064_2162_1_640 (ec76064_2162_1_15 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1036 ec76064_2162_1_1298) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2290 K b R M (ec76064_2162_1_1993 K b R M)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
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

@[reducible] noncomputable def ec74239_1292_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec74239_1292_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec74239_1292_1_4 ec74239_1292_1_142 ec74239_1292_1_64

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


