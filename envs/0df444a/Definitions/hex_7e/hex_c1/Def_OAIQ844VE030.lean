-- Prove2me | Definitions.hex_7e.hex_c1.Def_OAIQ844VE030
-- name    : OAIQ844VE030
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:49:15.575493+00:00
-- url     : https://prove2.me/theorems/7ec1ec6c-9ae9-5217-a48b-923275e7fe4f
-- title:
--   Definitions bundle OAIQ844VE030 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 993 declarations of OpenAI's Lean: 807 definitions and 186 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_1140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_1141`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_1142`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_1143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_126`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_130`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_135`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_153`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_165`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_167`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_170`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_177`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_180`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_189`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_193`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_194`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_203`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_217`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_226`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_235`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_246`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_270`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_288`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_304`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_308`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_330`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_338`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_340`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_347`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_377`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_387`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_5798_1_388` and 767 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_AmbientJets`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/AmbientJets.lean), [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_ChartComplexity`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartComplexity.lean), [`EffectiveVojta_Jacobian_IntegralLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/IntegralLabels.lean), [`EffectiveVojta_Jacobian_LabelBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelBounds.lean), [`EffectiveVojta_Jacobian_LabelLifts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelLifts.lean), [`EffectiveVojta_Jacobian_TargetLabel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetLabel.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean), [`Vojta_Geometry_Jacobian_WittRetraction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/WittRetraction.lean), [`Vojta_Geometry_WittTransition_ChartModels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/WittTransition/ChartModels.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE003`, `OAIQ844VE006`, `OAIQ844VE007`, `OAIQ844VE008` and `OAIQ844VE009` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE056`, `OAIQ844VE057`, `OAIQ844VE058`, `OAIQ844VE059`, `OAIQ844VE060`, `OAIQ844VE065`, `OAIQ844VE066`, `OAIQ844VE068`, `OAIQ844VE069`, `OAIQ844VE070` and `OAIQ844VE071`.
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
import Mathlib.Data.ZMod.Units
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
import Mathlib.RingTheory.PrincipalIdealDomain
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
import Definitions.hex_7f.hex_3a.Def_OAIQ844VE003
import Definitions.hex_3e.hex_a4.Def_OAIQ844VE006
import Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
import Definitions.hex_23.hex_da.Def_OAIQ844VE008
import Definitions.hex_fc.hex_0e.Def_OAIQ844VE009

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_WittRetraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ : Type} {p s : ℕ} [Fact p.Prime]

/-! ## Taylor through weight b with cleared scalar denominator -/

omit [Fact p.Prime] in
lemma cast_wtNat (m : σ × Fin s →₀ ℕ) :
    (wtNat p m : ℝ) = Finsupp.weight (wt p) m := by
  unfold wt; simp [wtNat, ← weight_natCast]

/-! ## Integer correction polynomials -/

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_AmbientJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ambient jet representatives on each chart

Write `P = p ^ m` for Witt length `m + 1`. Homogenization handles
nonintegral chart coordinates. Taylor truncation retracts the ambient
Witt space onto the chart through weight `P`.

On the jet through weight `3P/4`, the Jacobian factors behave as
scalars because they occur to the power `P`. This gives scaled
representatives with controlled degree for invariant derivatives
of low weight through weight `P/2`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {p m T : ℕ} [Fact p.Prime]

variable {I : Type} [Fintype I]

variable {Z : MvPolynomial I ℤ} {N : I → MvPolynomial I ℤ} {F : WP I (m + 1) (ZMod p)}
variable {n δ : ℝ}

omit [Fintype I] in
lemma err_deg (hz : Deg 1 n Z) (hn : ∀ i, Deg 1 n (N i)) :
    ∀ j, Deg 1 (n + 1) (err Z N j)
  | .inl _ => Deg.zero
  | .inr none => Deg.zero
  | .inr (some i) => by
      rw [err]
      exact Deg.sub (Deg.mul ((hn i).rename fun _ => le_rfl) (Deg.X le_rfl))
        (Deg.mul (hz.rename fun _ => le_rfl) (Deg.X le_rfl))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_IntegralLabels
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer labels

A label encodes the original tuple, a homogenizing coordinate, the
scaled chart coordinates and auxiliary Bézout coefficients. Three
derived coordinates encode the factors in the jet identities.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian MvPolynomial

namespace Index

variable {I A : Type} [Fintype I] [Fintype A]

lemma card : Fintype.card (Index I A) =
    Fintype.card I + Fintype.card A * Fintype.card I + Fintype.card A + 4 := by
  rw [← Fintype.card_congr (Index.proxyTypeEquiv (I := I) (A := A))]
  simp
  omega

end Index

namespace Frame

variable {I A : Type} (C : Frame I A)

variable [Fintype I] [DecidableEq I]

variable [Fintype A]

/-- Degree bounds for the gluing seed. The last inequality compares the
weighted degrees using the gcd and the dominant Jacobian at infinity. -/
def DegreeBounds (n δ K : ℝ) (h : Index I A → ℝ) : Prop :=
  0 ≤ h ∧ (∀ i, h (.x i) ≤ 1) ∧ (∀ i, h (.y C.star i) ≤ 1) ∧ h .w ≤ 1 ∧
    (Fintype.card I + 1 : ℝ) * C.T ≤ K ∧
    1 + weightedDegreeCost I n δ C.m C.T (Fintype.card I) 1 ≤ K ∧
    h .r + weightedDegreeCost I n δ C.m C.T (∑ i, h (.y C.star i)) (h .w) ≤ h .d - 1 / K

end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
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

theorem inv_rules (b : Bool) (x : ℝ) :
    L b (x⁻¹) = -ₗ L b x ∧
    (0 < x → 0 < x⁻¹) ∧ (x < 0 → x⁻¹ < 0) ∧
    (0 ≤ x → 0 ≤ x⁻¹) ∧ (x ≤ 0 → x⁻¹ ≤ 0) := by
  exact ⟨by simp [L_eq, RealTerm.neg, neg_div], inv_pos.mpr, inv_neg''.mpr,
    inv_nonneg.mpr, inv_nonpos.mpr⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem lift (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (0 < x → L b z = L b x +ₗ K b n d) ∧
    (x < 0 → L b z = L b x +ₗ K b n d) := by
  unfold Scale at h
  rw [h, Lsign, RealTerm.add, add_comm (L b x)]
  have u := (div_pos (pos p).1 (pos p).2).ne'
  exact ⟨fun hx => L_mul u hx.ne', fun hx => L_mul u hx.ne⟩

end Scale

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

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
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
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

namespace Short

variable {a b : ℤ}

lemma iff_abs : Short r a ↔ |(a : ℝ)| ≤ exp r := by rw [Short, Int.norm_eq_abs]
alias ⟨abs_le, _⟩ := iff_abs

lemma sum {f : I → ℤ} (hf : ∀ i, Short r (f i)) :
    Short (Fintype.card I + r) (∑ i, f i) := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ (fun i _ => hf i)).trans ?_)
  rw [Finset.card_univ, nsmul_eq_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans' (by simp))
    (Real.exp_pos r).le

end Short

namespace Frame

variable {A : Type} [Fintype A] (C : Frame I A)

variable {C}

namespace Bounds

variable (h : C.Bounds n r) {x : I → ℤ}
include h

variable [DecidableEq I]

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_33 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec70991_5798_1_5 I ec_h0)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec70991_5798_1_5 I ec_h0)).1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_61 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y a b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) x) a → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y) b → @Eq.{1} Real x y → @Eq.{1} Real a b :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec70991_5798_1_50 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_64 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y a b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) x) a → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y) b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) x y)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) a b) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec70991_5798_1_50 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_70 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70991_5798_1_50 I ec_h0) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70991_5798_1_50 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_81 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70991_5798_1_50 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_120

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_120

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_130 :
    Nat :=
  ec70991_5798_1_125 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_131 :
    Nat :=
  ec70991_5798_1_126 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_135 :
    Nat :=
  ec70991_5798_1_125 ec70991_5798_1_1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_138 :
    Nat :=
  ec70991_5798_1_126 ec70991_5798_1_1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_147 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_5798_1_118 I ec_h0 ec70991_5798_1_52

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_150 :
    Nat :=
  ec70991_5798_1_126 ec70991_5798_1_38

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_153 :
    Nat :=
  ec70991_5798_1_125 ec70991_5798_1_38

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_156 :
    Nat :=
  Nat.mul (nat_lit 4) ec70991_5798_1_135

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_161 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70991_5798_1_149 I ec_h0) (ec70991_5798_1_149 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70991_5798_1_149 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_165 :
    Nat :=
  ec70991_5798_1_125 ec70991_5798_1_62

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_167 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70991_5798_1_149 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_170 :
    Nat :=
  ec70991_5798_1_126 ec70991_5798_1_62

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_173 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70991_5798_1_162

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_177 :
    Nat :=
  ec70991_5798_1_126 ec70991_5798_1_89

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_180 :
    Nat :=
  ec70991_5798_1_125 ec70991_5798_1_89

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_189 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_5798_1_177

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_190 :
    Nat :=
  ec70991_5798_1_126 ec70991_5798_1_102

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_193 :
    Nat :=
  Nat.mul (nat_lit 8) ec70991_5798_1_180

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_194 :
    Nat :=
  ec70991_5798_1_125 ec70991_5798_1_102

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_203 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_5798_1_190

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_217 :
    Nat :=
  ec70991_5798_1_13 ec70991_5798_1_203

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_226 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_5798_1_85 I ec_h0 ec70991_5798_1_173

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_235 :
    Nat :=
  Nat.add ec70991_5798_1_156 ec70991_5798_1_131

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_246 :
    Nat :=
  Nat.add ec70991_5798_1_138 ec70991_5798_1_150

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_270 :
    Nat :=
  Nat.add ec70991_5798_1_193 ec70991_5798_1_131

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_288 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec70991_5798_1_270

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_302 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_294 r I ec_h0 A C) (ec70991_5798_1_294 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70991_5798_1_294 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_304 :
    Nat :=
  Nat.add ec70991_5798_1_170 ec70991_5798_1_190

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_308 :
    Nat :=
  Nat.add ec70991_5798_1_177 ec70991_5798_1_177

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_330 :
    Nat :=
  Nat.add ec70991_5798_1_194 ec70991_5798_1_189

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_338 :
    Nat :=
  Nat.add ec70991_5798_1_130 ec70991_5798_1_246

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_340 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec70991_5798_1_330

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_347 :
    Nat :=
  ec70991_5798_1_13 ec70991_5798_1_338

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_377 :
    Nat :=
  Nat.add ec70991_5798_1_153 ec70991_5798_1_304

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_387 :
    Nat :=
  Nat.add ec70991_5798_1_165 ec70991_5798_1_308

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_388 :
    Nat :=
  ec70991_5798_1_13 ec70991_5798_1_377

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_401 :
    Nat :=
  ec70991_5798_1_13 ec70991_5798_1_387

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_421 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_420 r I ec_h0 A C) (ec70991_5798_1_420 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70991_5798_1_420 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_430 :
    Nat :=
  Nat.add ec70991_5798_1_340 ec70991_5798_1_235

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_442 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_440 r I ec_h0 A C) (ec70991_5798_1_440 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70991_5798_1_440 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_444 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (b : Real), (@LE.le.{0} Real Real.instLE (ec70991_5798_1_438 r I ec_h0 A C) b → False) → @LT.lt.{0} Real Real.instLT b (ec70991_5798_1_438 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec70991_5798_1_438 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_477 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (b : Real), (@LE.le.{0} Real Real.instLE (ec70991_5798_1_472 r I ec_h0 A C) b → False) → @LT.lt.{0} Real Real.instLT b (ec70991_5798_1_472 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec70991_5798_1_472 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_478 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_472 r I ec_h0 A C) (ec70991_5798_1_472 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec70991_5798_1_472 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_484 :
    Nat :=
  Nat.add ec70991_5798_1_401 ec70991_5798_1_288

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_501 :
    Nat :=
  Nat.add ec70991_5798_1_347 ec70991_5798_1_388

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_534 :
    Nat :=
  Nat.add ec70991_5798_1_217 ec70991_5798_1_501

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_537 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec70991_5798_1_496 r I ec_h0 A C) (ec70991_5798_1_223 r I A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_496 r I ec_h0 A C) (ec70991_5798_1_223 r I A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @id.{0} (@LE.le.{0} Real Real.instLE (ec70991_5798_1_496 r I ec_h0 A C) (ec70991_5798_1_223 r I A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_561 :
    Nat :=
  Nat.add ec70991_5798_1_484 ec70991_5798_1_430

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_607 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C) d t :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_608 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_120 d) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_609 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_120 d) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_611 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_612 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_610 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_610 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_5798_1_610 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_613 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_610 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_610 r I ec_h0 A C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_5798_1_610 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_614 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) (Nat.mul (Nat.succ n) k) s :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_5798_1_610 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_615 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_610 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_610 r I ec_h0 A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) (Nat.add k l) Bool.true :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_5798_1_610 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_616 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_5798_1_610 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_617 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_610 r I ec_h0 A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_610 r I ec_h0 A C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_610 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_5798_1_610 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_666 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_5798_1_663 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_673 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_5798_1_663 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_676 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (ec70991_5798_1_77 I ec_h0) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_77 I ec_h0) y) (Nat.add k l) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_666 r n I ec_h0 A C (ec70991_5798_1_77 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_706 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C) ec70991_5798_1_102 (ec70991_5798_1_601 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_607 r I ec_h0 A C ec70991_5798_1_102 (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_601 r I ec_h0 A C) (ec70991_5798_1_611 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_707 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C)) (ec70991_5798_1_50 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_120 ec70991_5798_1_102) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_608 r I ec_h0 A C ec70991_5798_1_102 (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_601 r I ec_h0 A C) (ec70991_5798_1_611 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_712 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C)) (ec70991_5798_1_294 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_120 ec70991_5798_1_89) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_608 r I ec_h0 A C ec70991_5798_1_89 (ec70991_5798_1_294 r I ec_h0 A C) (ec70991_5798_1_598 r I ec_h0 A C) (ec70991_5798_1_706 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_713 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C) ec70991_5798_1_89 (ec70991_5798_1_598 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_607 r I ec_h0 A C ec70991_5798_1_89 (ec70991_5798_1_294 r I ec_h0 A C) (ec70991_5798_1_598 r I ec_h0 A C) (ec70991_5798_1_706 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_716 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C) ec70991_5798_1_62 (ec70991_5798_1_573 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_607 r I ec_h0 A C ec70991_5798_1_62 (ec70991_5798_1_420 r I ec_h0 A C) (ec70991_5798_1_573 r I ec_h0 A C) (ec70991_5798_1_713 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_719 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C) ec70991_5798_1_38 (ec70991_5798_1_510 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_607 r I ec_h0 A C ec70991_5798_1_38 (ec70991_5798_1_440 r I ec_h0 A C) (ec70991_5798_1_510 r I ec_h0 A C) (ec70991_5798_1_716 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_721 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C) ec70991_5798_1_1 (ec70991_5798_1_482 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_607 r I ec_h0 A C ec70991_5798_1_1 (ec70991_5798_1_149 I ec_h0) (ec70991_5798_1_482 r I ec_h0 A C) (ec70991_5798_1_719 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_723 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C)) (ec70991_5798_1_472 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_120 (nat_lit 1)) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_608 r I ec_h0 A C (nat_lit 1) (ec70991_5798_1_472 r I ec_h0 A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 192)) (ec70991_5798_1_721 r I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_785 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_472 r I ec_h0 A C) (ec70991_5798_1_485 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) (Nat.add ec70991_5798_1_130 ec70991_5798_1_246) Bool.false :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_613 r I ec_h0 A C (ec70991_5798_1_472 r I ec_h0 A C) (ec70991_5798_1_485 r I ec_h0 A C) ec70991_5798_1_130 ec70991_5798_1_246 (ec70991_5798_1_609 r I ec_h0 A C (nat_lit 1) (ec70991_5798_1_472 r I ec_h0 A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 192)) (ec70991_5798_1_721 r I ec_h0 A C)) (ec70991_5798_1_617 r I ec_h0 A C (ec70991_5798_1_149 I ec_h0) (ec70991_5798_1_440 r I ec_h0 A C) ec70991_5798_1_138 ec70991_5798_1_150 (ec70991_5798_1_608 r I ec_h0 A C ec70991_5798_1_1 (ec70991_5798_1_149 I ec_h0) (ec70991_5798_1_482 r I ec_h0 A C) (ec70991_5798_1_719 r I ec_h0 A C)) (ec70991_5798_1_608 r I ec_h0 A C ec70991_5798_1_38 (ec70991_5798_1_440 r I ec_h0 A C) (ec70991_5798_1_510 r I ec_h0 A C) (ec70991_5798_1_716 r I ec_h0 A C)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1140 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_5798_1_81 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1141 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_5798_1_50 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1142 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_5798_1_149 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1143 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_5798_1_167 I ec_h0

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_5 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65580) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129808) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33836) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66480) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_24 :
    Real → Real :=
  fun (r : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103328) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206560) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_33 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_38 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119056) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44752) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35472) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_56 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 105968) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 162864) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42540) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_70 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27792) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_84 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 161840) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_88 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129808) ec70991_6921_1_16

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 161840) ec70991_6921_1_86

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec70991_6921_1_23

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_111 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70991_6921_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70991_6921_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec70991_6921_1_10

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec70991_6921_1_74

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44752) ec70991_6921_1_45

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec70991_6921_1_4

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70991_6921_1_79

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70991_6921_1_21

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_119 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec70991_6921_1_37 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec70991_6921_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec70991_6921_1_37

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) ec70991_6921_1_78

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 105968) ec70991_6921_1_59

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_123 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec70991_6921_1_21 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70991_6921_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec70991_6921_1_21

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_125 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec70991_6921_1_74 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec70991_6921_1_74) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec70991_6921_1_74

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65580) ec70991_6921_1_7

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 162864) ec70991_6921_1_65

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66480) ec70991_6921_1_22

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_132 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119056) ec70991_6921_1_40

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec70991_6921_1_85

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103328) ec70991_6921_1_29

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_135 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206560) ec70991_6921_1_30

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33836) ec70991_6921_1_17

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42540) ec70991_6921_1_66

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_138 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70991_6921_1_4 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec70991_6921_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec70991_6921_1_4

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_139 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_33 n) → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_33 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_33 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec70991_6921_1_51

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_141 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec70991_6921_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec70991_6921_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec70991_6921_1_23

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec70991_6921_1_37

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_146 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec70991_6921_1_33 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70991_6921_1_55

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) ec70991_6921_1_25

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27792) ec70991_6921_1_80

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_152 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec70991_6921_1_51 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec70991_6921_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec70991_6921_1_51

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70991_6921_1_10

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35472) ec70991_6921_1_49

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_153

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_140

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_159 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_97 → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_97 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_97

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_153

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70991_6921_1_97

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec70991_6921_1_97

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec70991_6921_1_91

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_140

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_133

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_173 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70991_6921_1_98

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_174 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_133

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35472) ec70991_6921_1_154

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44752) ec70991_6921_1_114

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec70991_6921_1_117

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) ec70991_6921_1_148

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec70991_6921_1_115

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec70991_6921_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70991_6921_1_140

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27792) ec70991_6921_1_149

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103328) ec70991_6921_1_134

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 161840) ec70991_6921_1_108

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_185 :
    Nat :=
  ec70991_6921_1_158 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) ec70991_6921_1_116

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_188 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec70991_6921_1_140), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70991_6921_1_140 s ec70991_6921_1_140 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3400) ec70991_6921_1_140

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_189 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206560) ec70991_6921_1_135

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_190 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec70991_6921_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec70991_6921_1_109) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec70991_6921_1_109

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66480) ec70991_6921_1_131

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42540) ec70991_6921_1_137

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_195 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec70991_6921_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70991_6921_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70991_6921_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_140 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3400) ec70991_6921_1_140

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_196 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec70991_6921_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70991_6921_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec70991_6921_1_140 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_140 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3400) ec70991_6921_1_140

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_197 :
    Nat :=
  ec70991_6921_1_174 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_198 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec70991_6921_1_140) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70991_6921_1_140 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec70991_6921_1_140 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3400) ec70991_6921_1_140

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_199 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70991_6921_1_115 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec70991_6921_1_115) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) ec70991_6921_1_115

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec70991_6921_1_109

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70991_6921_1_147

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec70991_6921_1_112

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119056) ec70991_6921_1_132

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_210 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec70991_6921_1_143 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec70991_6921_1_143) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec70991_6921_1_143

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) ec70991_6921_1_120

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_212 :
    Nat :=
  ec70991_6921_1_171 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_214 :
    Nat :=
  ec70991_6921_1_172 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_216 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 162864) ec70991_6921_1_128

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec70991_6921_1_143

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129808) ec70991_6921_1_106

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70991_6921_1_153

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_220 :
    Nat :=
  ec70991_6921_1_161 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_221 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70991_6921_1_153 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70991_6921_1_153) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec70991_6921_1_153

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33836) ec70991_6921_1_136

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65580) ec70991_6921_1_126

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 105968) ec70991_6921_1_122

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_225 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec70991_6921_1_112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec70991_6921_1_112) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) ec70991_6921_1_112

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_226 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_217

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_228 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_176

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_229 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_176

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_230 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_219

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_231 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h1 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70991_6921_1_160 A ec_h1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_233 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70991_6921_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_234 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec70991_6921_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_236 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec70991_6921_1_156 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_239 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_179

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_241 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9223372036854775808) ec70991_6921_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_243 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_219

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_244 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8075) ec70991_6921_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_245 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_203

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_246 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_194

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_247 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_177

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_249 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec70991_6921_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_250 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_179

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_251 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec70991_6921_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_252 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h1 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_160 A ec_h1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_255 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_186

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_256 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_194

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_257 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_203

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_258 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_217

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_260 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_177

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_261 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70991_6921_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_262 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_156 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_263 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_186

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_264 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec70991_6921_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_265 :
    ∀ (c : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155 → @LE.le.{0} Real Real.instLE ec70991_6921_1_155 c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_266 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_6921_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_268 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70991_6921_1_179) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_179 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2724) ec70991_6921_1_179

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70991_6921_1_179 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_271 :
    Nat :=
  ec70991_6921_1_260 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_272 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_6921_1_185

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_273 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec70991_6921_1_177), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 s ec70991_6921_1_177 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 16) ec70991_6921_1_177

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129808) ec70991_6921_1_218

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_275 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 105968) ec70991_6921_1_224

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_276 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) ec70991_6921_1_211

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_277 :
    Nat :=
  ec70991_6921_1_263 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206560) ec70991_6921_1_189

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_280 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec70991_6921_1_177) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 16) ec70991_6921_1_177 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec70991_6921_1_177

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_281 :
    Nat :=
  ec70991_6921_1_174 ec70991_6921_1_85

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_282 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec70991_6921_1_38 ec70991_6921_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_283 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70991_6921_1_179) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2724) ec70991_6921_1_179

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_285 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66480) ec70991_6921_1_192

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  ec70991_6921_1_88 ec70991_6921_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_287 :
    Nat :=
  ec70991_6921_1_245 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_288 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70991_6921_1_179), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 s ec70991_6921_1_179 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2724) ec70991_6921_1_179

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70991_6921_1_10 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec70991_6921_1_10) :=
  ec70991_6921_1_111 ec70991_6921_1_91

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_290 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27792) ec70991_6921_1_181

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_291 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec70991_6921_1_203), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 s ec70991_6921_1_203 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 5776) ec70991_6921_1_203

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_292 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec70991_6921_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_293 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec70991_6921_1_203) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 5776) ec70991_6921_1_203

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_295 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_266

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec70991_6921_1_200

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_297 :
    Nat :=
  ec70991_6921_1_239 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33836) ec70991_6921_1_222

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_299 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70991_6921_1_219) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_219 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_219 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec70991_6921_1_219

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_300 :
    Nat :=
  ec70991_6921_1_250 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 161840) ec70991_6921_1_183

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_302 :
    Nat :=
  ec70991_6921_1_258 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_303 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec70991_6921_1_177) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_177 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 16) ec70991_6921_1_177

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_304 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec70991_6921_1_200 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) ec70991_6921_1_200) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) ec70991_6921_1_200

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_305 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec70991_6921_1_177) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 16) ec70991_6921_1_177

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_306 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70991_6921_1_179) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2724) ec70991_6921_1_179 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2724) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_179 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2724) ec70991_6921_1_179

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_309 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70991_6921_1_219) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_219 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_6921_1_219 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_219 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec70991_6921_1_219

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_310 :
    Nat :=
  ec70991_6921_1_230 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 105968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 105968) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 105968) (nat_lit 1) ec70991_6921_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 105968))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_312 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec70991_6921_1_203) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70991_6921_1_203 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70991_6921_1_203 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 5776) ec70991_6921_1_203 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70991_6921_1_203 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec70991_6921_1_203

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  ec70991_6921_1_70 ec70991_6921_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_314 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 162864) ec70991_6921_1_216

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_315 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec70991_6921_1_261 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec70991_6921_1_261 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec70991_6921_1_261

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_316 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70991_6921_1_219) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_219 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_6921_1_219 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_219 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec70991_6921_1_219

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35472) ec70991_6921_1_175

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_318 :
    Nat :=
  ec70991_6921_1_157 ec70991_6921_1_10

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_319 :
    Nat :=
  ec70991_6921_1_255 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70991_6921_1_219 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec70991_6921_1_219

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_321 :
    Nat :=
  ec70991_6921_1_171 ec70991_6921_1_51

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec70991_6921_1_203 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70991_6921_1_203

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_323 :
    Nat :=
  ec70991_6921_1_161 ec70991_6921_1_10

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 129808) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129808) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 129808) (nat_lit 1) ec70991_6921_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 129808))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_325 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  ec70991_6921_1_5 ec70991_6921_1_97 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_326 :
    Nat :=
  ec70991_6921_1_226 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_327 :
    Nat :=
  ec70991_6921_1_256 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_329 :
    Nat :=
  ec70991_6921_1_246 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_330 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec70991_6921_1_203) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70991_6921_1_203 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_203 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 5776) ec70991_6921_1_203

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_331 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) ec70991_6921_1_203) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 5776) ec70991_6921_1_203 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5776) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5776) ec70991_6921_1_203 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_203 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 5776) ec70991_6921_1_203

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_334 :
    Nat :=
  ec70991_6921_1_243 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119056) ec70991_6921_1_204

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_336 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_197

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_337 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec70991_6921_1_38 ec70991_6921_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_338 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_6921_1_212

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec70991_6921_1_217

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65580) ec70991_6921_1_223

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_341 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70991_6921_1_179) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2724) ec70991_6921_1_179 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec70991_6921_1_179 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2724) ec70991_6921_1_179

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_342 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_185

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_343 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec70991_6921_1_177) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec70991_6921_1_177 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec70991_6921_1_177 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_177 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 16) ec70991_6921_1_177

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70991_6921_1_202

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_345 :
    Nat :=
  ec70991_6921_1_247 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_346 :
    Nat :=
  ec70991_6921_1_257 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_348 :
    Nat :=
  ec70991_6921_1_229 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_349 :
    Nat :=
  ec70991_6921_1_228 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_350 :
    Nat :=
  Nat.mul (nat_lit 10) ec70991_6921_1_214

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_351 :
    Nat :=
  ec70991_6921_1_158 ec70991_6921_1_51

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_352 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) ec70991_6921_1_178

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103328) ec70991_6921_1_182

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_354 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_6921_1_220

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_355 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec70991_6921_1_219), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec70991_6921_1_219 s ec70991_6921_1_219 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec70991_6921_1_219

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_356 :
    Nat → Nat :=
  Nat.add ec70991_6921_1_271

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_357 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_339

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_358 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_340

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_360 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_296

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_361 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_352

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_364 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_339

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_366 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) ec70991_6921_1_115 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) ec70991_6921_1_115) :=
  fun (n : Real) ↦ ec70991_6921_1_199 (ec70991_6921_1_33 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_369 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_340

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_370 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_298

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_372 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_298

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_373 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_276

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_374 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_276

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_375 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_352

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_376 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_296

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_377 :
    Nat :=
  ec70991_6921_1_375 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_378 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec70991_6921_1_296) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3236) ec70991_6921_1_296

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_380 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103328) ec70991_6921_1_353

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_383 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_6921_1_271

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_384 :
    Nat :=
  ec70991_6921_1_373 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_385 :
    Nat :=
  ec70991_6921_1_260 ec70991_6921_1_21

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_386 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) (nat_lit 1)) :=
  ec70991_6921_1_88 ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_387 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129808) ec70991_6921_1_274

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_388 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_6921_1_321

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_389 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec70991_6921_1_296) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70991_6921_1_296 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_296 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3236) ec70991_6921_1_296

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_390 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 162864) ec70991_6921_1_314

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_391 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 162864) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 162864) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 162864) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 162864))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_392 :
    Nat :=
  Nat.mul (nat_lit 425) ec70991_6921_1_349

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_393 :
    Nat :=
  ec70991_6921_1_255 ec70991_6921_1_79

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_394 :
    Nat :=
  ec70991_6921_1_246 ec70991_6921_1_66

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_395 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 65580) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 65580) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 65580) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 65580))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_396 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66480) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66480) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66480) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 66480))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_397 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_351

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_399 :
    Nat :=
  Nat.mul (nat_lit 10) ec70991_6921_1_277

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_400 :
    Nat :=
  ec70991_6921_1_372 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_401 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119056) ec70991_6921_1_335

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5776) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)) :=
  ec70991_6921_1_70 ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_404 :
    Nat :=
  ec70991_6921_1_370 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_405 :
    Nat :=
  ec70991_6921_1_250 ec70991_6921_1_4

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_406 :
    Nat :=
  ec70991_6921_1_228 ec70991_6921_1_45

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_407 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_6921_1_351

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_408 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35472) ec70991_6921_1_317

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_411 :
    Nat :=
  ec70991_6921_1_247 ec70991_6921_1_21

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_412 :
    Nat :=
  ec70991_6921_1_245 ec70991_6921_1_74

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_414 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec70991_6921_1_296), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 s ec70991_6921_1_296 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3236) ec70991_6921_1_296

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_415 :
    Nat :=
  ec70991_6921_1_226 ec70991_6921_1_37

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_416 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_334

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_417 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_6921_1_287

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_418 :
    Nat :=
  ec70991_6921_1_358 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_419 :
    Nat :=
  Nat.mul (nat_lit 425) ec70991_6921_1_297

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_420 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 105968) ec70991_6921_1_275

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 33836) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 33836) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 33836) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 33836))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_422 :
    Nat :=
  ec70991_6921_1_361 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_423 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_425 :
    Nat :=
  ec70991_6921_1_369 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec70991_6921_1_296 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70991_6921_1_296

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_427 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 119056) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119056) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 119056) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 119056))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_428 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_323

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_430 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 161840) ec70991_6921_1_301

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_431 :
    Nat :=
  ec70991_6921_1_364 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_432 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66480) ec70991_6921_1_285

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_433 :
    (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_38 (ec70991_6921_1_156 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206560) ec70991_6921_1_279

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_435 :
    Nat :=
  ec70991_6921_1_257 ec70991_6921_1_74

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_436 :
    Nat :=
  ec70991_6921_1_229 ec70991_6921_1_45

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_437 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103328) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103328) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103328) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36893488147419103328))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_438 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206560) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206560) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206560))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_439 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8884))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_440 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 161840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 161840) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 161840) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 161840))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_441 :
    Nat :=
  ec70991_6921_1_230 ec70991_6921_1_10

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_442 :
    Nat :=
  ec70991_6921_1_243 ec70991_6921_1_10

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_443 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_319

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_444 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42540) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42540) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42540) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42540))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_445 :
    Nat :=
  Nat.mul (nat_lit 425) ec70991_6921_1_327

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_447 :
    Nat :=
  ec70991_6921_1_239 ec70991_6921_1_4

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_448 :
    Nat :=
  ec70991_6921_1_357 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_449 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec70991_6921_1_344

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_450 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_345

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16948) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16948) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16948) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16948))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_452 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec70991_6921_1_296) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3236) ec70991_6921_1_296 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3236) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3236) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70991_6921_1_296 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_296 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3236) ec70991_6921_1_296

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_453 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35472) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 35472))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_455 :
    Nat :=
  Nat.mul (nat_lit 425) ec70991_6921_1_300

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_456 :
    Nat :=
  ec70991_6921_1_374 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_457 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_458 :
    Nat :=
  ec70991_6921_1_258 ec70991_6921_1_37

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_459 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3236) ec70991_6921_1_296) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70991_6921_1_296 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70991_6921_1_296 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 3236) ec70991_6921_1_296 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec70991_6921_1_296 slots) k s → @LE.le.{0} Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3236) ec70991_6921_1_296

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_460 :
    Nat :=
  ec70991_6921_1_376 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_461 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_173 ec70991_6921_1_97

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_462 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27792) ec70991_6921_1_290

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_463 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_465 :
    Nat :=
  ec70991_6921_1_360 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44752) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44752) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44752) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44752))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_468 :
    Nat :=
  ec70991_6921_1_256 ec70991_6921_1_66

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_469 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2724) (nat_lit 1)) :=
  ec70991_6921_1_84 ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_470 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec70991_6921_1_56 ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_471 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27792) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27792) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27792) (nat_lit 1) ec70991_6921_1_155 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27792))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_472 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_6921_1_310

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_473 :
    Nat :=
  ec70991_6921_1_44 ec70991_6921_1_342

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_474 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_434

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_476 :
    Nat → Nat :=
  Nat.add ec70991_6921_1_416

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_478 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_479 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec70991_6921_1_336

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_481 :
    Nat → Nat :=
  Nat.add ec70991_6921_1_455

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_482 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_434

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_484 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_6921_1_449

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_487 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_6921_1_449

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_491 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_422

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_492 :
    Nat :=
  ec70991_6921_1_263 ec70991_6921_1_116

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_493 :
    Nat :=
  ec70991_6921_1_487 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_494 :
    Nat :=
  ec70991_6921_1_369 ec70991_6921_1_7

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 129808) ec70991_6921_1_387

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_496 :
    Nat :=
  Nat.mul (nat_lit 8075) ec70991_6921_1_400

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_497 :
    Nat :=
  ec70991_6921_1_258 ec70991_6921_1_143

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_498 :
    Nat :=
  Nat.mul (nat_lit 128) ec70991_6921_1_447

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_499 :
    Nat :=
  ec70991_6921_1_474 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_500 :
    Nat :=
  ec70991_6921_1_376 ec70991_6921_1_23

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_501 :
    Nat :=
  ec70991_6921_1_239 ec70991_6921_1_115

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_502 :
    Nat :=
  ec70991_6921_1_370 ec70991_6921_1_17

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_503 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 119056) ec70991_6921_1_401

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_504 :
    Nat :=
  ec70991_6921_1_357 ec70991_6921_1_37

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_505 :
    Nat :=
  Nat.mul (nat_lit 8075) ec70991_6921_1_418

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_506 :
    Nat :=
  ec70991_6921_1_243 ec70991_6921_1_153

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_507 :
    Nat :=
  ec70991_6921_1_256 ec70991_6921_1_137

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_508 :
    Nat :=
  Nat.mul (nat_lit 2125) ec70991_6921_1_377

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_509 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_6921_1_415

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_510 :
    Nat :=
  Nat.mul (nat_lit 128) ec70991_6921_1_436

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_511 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_6921_1_435

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_512 :
    Nat :=
  ec70991_6921_1_482 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_513 :
    Nat :=
  ec70991_6921_1_375 ec70991_6921_1_25

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_514 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35472) ec70991_6921_1_408

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_515 :
    Nat :=
  ec70991_6921_1_361 ec70991_6921_1_25

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27792) ec70991_6921_1_462

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_517 :
    Nat :=
  ec70991_6921_1_230 ec70991_6921_1_153

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_518 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_6921_1_448

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_519 :
    Nat :=
  ec70991_6921_1_484 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_520 :
    Nat :=
  Nat.mul (nat_lit 128) ec70991_6921_1_460

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_521 :
    Nat :=
  ec70991_6921_1_245 ec70991_6921_1_112

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_522 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103328) ec70991_6921_1_380

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_523 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_6921_1_385

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_524 :
    Nat :=
  ec70991_6921_1_260 ec70991_6921_1_117

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_525 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_442

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_526 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_425

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_527 :
    Nat :=
  Nat.mul (nat_lit 2125) ec70991_6921_1_384

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_528 :
    Nat :=
  ec70991_6921_1_360 ec70991_6921_1_23

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_530 :
    Nat :=
  Nat.mul (nat_lit 425) ec70991_6921_1_405

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_531 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 105968) ec70991_6921_1_420

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66480) ec70991_6921_1_432

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_533 :
    Nat :=
  ec70991_6921_1_374 ec70991_6921_1_78

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_534 :
    Nat :=
  ec70991_6921_1_250 ec70991_6921_1_115

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_535 :
    Nat :=
  Nat.mul (nat_lit 128) ec70991_6921_1_394

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_536 :
    Nat :=
  ec70991_6921_1_364 ec70991_6921_1_37

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_538 :
    Nat :=
  ec70991_6921_1_358 ec70991_6921_1_7

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_539 :
    Nat :=
  ec70991_6921_1_246 ec70991_6921_1_137

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_540 :
    Nat :=
  ec70991_6921_1_257 ec70991_6921_1_112

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_541 :
    Nat :=
  ec70991_6921_1_373 ec70991_6921_1_78

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_542 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_262 I ec_h0) ec70991_6921_1_98

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_543 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 161840) ec70991_6921_1_430

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_544 :
    Nat :=
  Nat.mul (nat_lit 297) ec70991_6921_1_465

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_545 :
    Nat :=
  Nat.mul (nat_lit 19) ec70991_6921_1_468

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_546 :
    Nat :=
  Nat.mul (nat_lit 20) ec70991_6921_1_406

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_547 :
    Nat :=
  ec70991_6921_1_247 ec70991_6921_1_117

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_548 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 162864) ec70991_6921_1_390

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_549 :
    Nat :=
  ec70991_6921_1_229 ec70991_6921_1_114

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_550 :
    Nat :=
  ec70991_6921_1_372 ec70991_6921_1_17

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_551 :
    Nat :=
  ec70991_6921_1_228 ec70991_6921_1_114

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_553 :
    Nat → Nat :=
  Nat.add ec70991_6921_1_524

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_556 :
    Nat → Nat :=
  Nat.add ec70991_6921_1_525

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_557 :
    Nat :=
  ec70991_6921_1_44 ec70991_6921_1_397

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_560 :
    Nat → Nat :=
  Nat.add ec70991_6921_1_534

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_561 :
    Nat :=
  ec70991_6921_1_54 ec70991_6921_1_443

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_562 :
    Nat :=
  Nat.add ec70991_6921_1_513 (nat_lit 0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_564 :
    Nat :=
  Nat.add ec70991_6921_1_538 (nat_lit 0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_565 :
    Nat :=
  ec70991_6921_1_376 ec70991_6921_1_109

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_569 :
    Nat :=
  ec70991_6921_1_487 ec70991_6921_1_55

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_571 :
    Nat :=
  ec70991_6921_1_370 ec70991_6921_1_136

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_572 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_6921_1_540

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_575 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_6921_1_517

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_576 :
    Nat :=
  ec70991_6921_1_474 ec70991_6921_1_30

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_578 :
    Nat :=
  ec70991_6921_1_374 ec70991_6921_1_120

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_579 :
    Nat :=
  Nat.mul (nat_lit 128) ec70991_6921_1_501

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_580 :
    Nat :=
  ec70991_6921_1_364 ec70991_6921_1_143

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_581 :
    Nat :=
  ec70991_6921_1_482 ec70991_6921_1_30

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_582 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_506

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_583 :
    Nat :=
  ec70991_6921_1_361 ec70991_6921_1_148

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_585 :
    Nat :=
  ec70991_6921_1_484 ec70991_6921_1_55

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_587 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_6921_1_521

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_589 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_512

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_590 :
    Nat :=
  ec70991_6921_1_360 ec70991_6921_1_109

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_591 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec70991_6921_1_499

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_592 :
    Nat :=
  ec70991_6921_1_369 ec70991_6921_1_126

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_593 :
    Nat :=
  ec70991_6921_1_375 ec70991_6921_1_148

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_596 :
    Nat :=
  ec70991_6921_1_358 ec70991_6921_1_126

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_597 :
    Nat :=
  ec70991_6921_1_373 ec70991_6921_1_120

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_598 :
    Nat :=
  Nat.mul (nat_lit 297) ec70991_6921_1_528

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_601 :
    Nat :=
  ec70991_6921_1_372 ec70991_6921_1_136

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_603 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 76)) ec70991_6921_1_491

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_605 :
    Nat → Nat :=
  Nat.add ec70991_6921_1_582

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_608 :
    Nat :=
  ec70991_6921_1_8 ec70991_6921_1_526

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_609 :
    Nat :=
  Nat.mul (nat_lit 32) ec70991_6921_1_578

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_610 :
    Nat :=
  ec70991_6921_1_376 ec70991_6921_1_200

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_612 :
    Nat :=
  ec70991_6921_1_373 ec70991_6921_1_211

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_614 :
    Nat :=
  ec70991_6921_1_369 ec70991_6921_1_223

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_617 :
    Nat :=
  ec70991_6921_1_374 ec70991_6921_1_211

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_618 :
    Nat :=
  ec70991_6921_1_474 ec70991_6921_1_135

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_620 :
    Nat :=
  ec70991_6921_1_482 ec70991_6921_1_135

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_622 :
    Nat :=
  ec70991_6921_1_370 ec70991_6921_1_222

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_623 :
    Nat :=
  Nat.mul (nat_lit 64) ec70991_6921_1_583

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_624 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_6921_1_590

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_627 :
    Nat :=
  ec70991_6921_1_364 ec70991_6921_1_217

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_628 :
    Nat :=
  ec70991_6921_1_360 ec70991_6921_1_200

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_630 :
    Nat :=
  ec70991_6921_1_487 ec70991_6921_1_147

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_631 :
    Nat :=
  Nat.mul (nat_lit 63) ec70991_6921_1_592

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_632 :
    Nat :=
  ec70991_6921_1_357 ec70991_6921_1_217

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_633 :
    Nat :=
  ec70991_6921_1_361 ec70991_6921_1_178

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_636 :
    Nat :=
  Nat.mul (nat_lit 128) ec70991_6921_1_571

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_639 :
    Nat :=
  ec70991_6921_1_372 ec70991_6921_1_222

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_640 :
    Nat :=
  ec70991_6921_1_484 ec70991_6921_1_147

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_649 :
    Nat :=
  ec70991_6921_1_43 ec70991_6921_1_562

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_651 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec70991_6921_1_589

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_653 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_564

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_660 :
    Nat :=
  ec70991_6921_1_474 ec70991_6921_1_189

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_661 :
    Nat :=
  ec70991_6921_1_487 ec70991_6921_1_202

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_664 :
    Nat :=
  Nat.add ec70991_6921_1_318 ec70991_6921_1_354

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_665 :
    Real :=
  ec70991_6921_1_72 (ec70991_6921_1_87 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec70991_6921_1_151)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_669 :
    Nat :=
  Nat.add ec70991_6921_1_350 ec70991_6921_1_281

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_671 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_617

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_672 :
    Nat :=
  Nat.mul (nat_lit 32) ec70991_6921_1_633

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_675 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_6921_1_628

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_677 :
    Nat :=
  ec70991_6921_1_484 ec70991_6921_1_202

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_678 :
    Nat :=
  Nat.mul (nat_lit 128) ec70991_6921_1_610

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_684 :
    Nat :=
  ec70991_6921_1_482 ec70991_6921_1_189

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_687 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_6921_1_622

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_689 :
    Nat :=
  Nat.mul (nat_lit 128) ec70991_6921_1_614

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_697 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_648 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_699 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec70991_6921_1_150 ec70991_6921_1_168)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_700 :
    Nat :=
  ec70991_6921_1_482 ec70991_6921_1_279

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_703 :
    Nat :=
  Nat.add ec70991_6921_1_338 ec70991_6921_1_407

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_707 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_6921_1_665

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_709 :
    Nat :=
  ec70991_6921_1_474 ec70991_6921_1_279

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_711 :
    Nat :=
  ec70991_6921_1_484 ec70991_6921_1_344

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_713 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_697 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_719 :
    Nat :=
  Nat.add ec70991_6921_1_388 ec70991_6921_1_272

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_725 :
    Nat :=
  Nat.add ec70991_6921_1_346 ec70991_6921_1_412

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_726 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_6921_1_661

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_727 :
    Nat :=
  Nat.add ec70991_6921_1_326 ec70991_6921_1_458

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_729 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_687

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_734 :
    Nat :=
  ec70991_6921_1_43 ec70991_6921_1_671

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_738 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_723 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_742 :
    Nat :=
  Nat.add ec70991_6921_1_399 ec70991_6921_1_393

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_744 :
    Nat :=
  ec70991_6921_1_560 ec70991_6921_1_297

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_745 :
    Nat :=
  Nat.add ec70991_6921_1_492 ec70991_6921_1_319

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_746 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 63) ec70991_6921_1_699

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_749 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70991_6921_1_699

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_752 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec70991_6921_1_699

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_754 :
    Nat :=
  ec70991_6921_1_553 ec70991_6921_1_345

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_755 :
    Nat :=
  Nat.add ec70991_6921_1_383 ec70991_6921_1_411

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_758 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec70991_6921_1_707

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_763 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec70991_6921_1_699

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_765 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70991_6921_1_699

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_769 :
    Nat :=
  ec70991_6921_1_44 ec70991_6921_1_725

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_773 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec70991_6921_1_727

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_779 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70991_6921_1_248) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec70991_6921_1_155)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70991_6921_1_248 ec70991_6921_1_155 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec70991_6921_1_150)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_787 :
    Nat :=
  Nat.add ec70991_6921_1_435 ec70991_6921_1_521

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_788 :
    Nat :=
  Nat.add ec70991_6921_1_411 ec70991_6921_1_547

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_790 :
    Nat :=
  Nat.add ec70991_6921_1_547 ec70991_6921_1_411

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_793 :
    Nat :=
  Nat.add ec70991_6921_1_441 ec70991_6921_1_517

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_794 :
    Nat :=
  ec70991_6921_1_553 ec70991_6921_1_411

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_797 :
    Nat :=
  Nat.add ec70991_6921_1_472 ec70991_6921_1_517

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_798 :
    Nat :=
  Nat.add ec70991_6921_1_392 ec70991_6921_1_510

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_802 :
    Nat :=
  Nat.add ec70991_6921_1_517 ec70991_6921_1_441

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_804 :
    Nat :=
  ec70991_6921_1_560 ec70991_6921_1_447

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_807 :
    Nat :=
  Nat.add ec70991_6921_1_575 ec70991_6921_1_310

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_810 :
    Nat :=
  ec70991_6921_1_481 ec70991_6921_1_498

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_812 :
    Nat :=
  Nat.add ec70991_6921_1_445 ec70991_6921_1_535

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_814 :
    Nat :=
  Nat.add ec70991_6921_1_405 ec70991_6921_1_501

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_815 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_707 → @LE.le.{0} Real Real.instLE ec70991_6921_1_707 (ec70991_6921_1_33 n) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_6921_1_33 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_707 (ec70991_6921_1_33 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_821 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_744

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_827 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_6921_1_665) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec70991_6921_1_665 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_828 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_6921_1_248 (ec70991_6921_1_648 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_830 :
    Nat :=
  Nat.add ec70991_6921_1_465 ec70991_6921_1_565

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_836 :
    Nat :=
  Nat.add ec70991_6921_1_518 ec70991_6921_1_536

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_837 :
    Nat :=
  Nat.add ec70991_6921_1_509 ec70991_6921_1_497

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_839 :
    Nat :=
  ec70991_6921_1_481 ec70991_6921_1_579

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_844 :
    Nat :=
  Nat.add ec70991_6921_1_572 ec70991_6921_1_417

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_849 :
    Nat :=
  Nat.add ec70991_6921_1_546 ec70991_6921_1_549

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_851 :
    Nat :=
  Nat.add ec70991_6921_1_593 ec70991_6921_1_422

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_853 :
    Nat :=
  Nat.add ec70991_6921_1_545 ec70991_6921_1_539

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_855 :
    Nat :=
  Nat.add ec70991_6921_1_596 ec70991_6921_1_425

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_856 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_91 → @LE.le.{0} Real Real.instLE ec70991_6921_1_91 ec70991_6921_1_707 → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_707 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_91 ec70991_6921_1_707

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_858 :
    @LE.le.{0} Real Real.instLE ec70991_6921_1_699 ec70991_6921_1_98 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70991_6921_1_98 ec70991_6921_1_699 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_859 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_804

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_862 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 19)) ec70991_6921_1_798

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_865 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_814

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_869 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18)) ec70991_6921_1_812

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_870 :
    Nat :=
  ec70991_6921_1_44 ec70991_6921_1_787

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_877 :
    Nat :=
  Nat.add ec70991_6921_1_530 ec70991_6921_1_579

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_886 :
    Nat :=
  Nat.add ec70991_6921_1_632 ec70991_6921_1_431

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_887 :
    Nat :=
  Nat.add ec70991_6921_1_598 ec70991_6921_1_520

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_894 :
    Nat :=
  Nat.add ec70991_6921_1_511 ec70991_6921_1_587

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_896 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_849

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_900 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_830

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_901 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec70991_6921_1_851

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_903 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8063)) ec70991_6921_1_855

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_904 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_853

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_913 :
    Nat :=
  Nat.add ec70991_6921_1_496 ec70991_6921_1_636

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_915 :
    Nat :=
  Nat.add ec70991_6921_1_528 ec70991_6921_1_610

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_917 :
    Nat :=
  Nat.add ec70991_6921_1_591 ec70991_6921_1_581

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_920 :
    Nat :=
  Nat.add ec70991_6921_1_675 ec70991_6921_1_465

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_921 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70991_6921_1_665) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec70991_6921_1_155)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70991_6921_1_665 ec70991_6921_1_155 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_933 :
    Nat :=
  Nat.add ec70991_6921_1_527 ec70991_6921_1_609

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_935 :
    Real :=
  ec70991_6921_1_295 ec70991_6921_1_752

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_936 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_6921_1_899 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_937 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h1 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_6921_1_252 A ec_h1) ec70991_6921_1_763

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_938 :
    Real :=
  ec70991_6921_1_295 ec70991_6921_1_749

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_939 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70991_6921_1_699) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec70991_6921_1_155)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70991_6921_1_699 ec70991_6921_1_155 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_941 :
    Real :=
  ec70991_6921_1_295 ec70991_6921_1_746

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_949 :
    Nat :=
  Nat.add ec70991_6921_1_601 ec70991_6921_1_639

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_955 :
    Nat :=
  Nat.add ec70991_6921_1_569 ec70991_6921_1_640

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_957 :
    Nat :=
  Nat.add ec70991_6921_1_508 ec70991_6921_1_672

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_959 :
    Nat :=
  Nat.add ec70991_6921_1_576 ec70991_6921_1_620

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_962 :
    Nat :=
  Nat.add ec70991_6921_1_627 ec70991_6921_1_580

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_966 :
    Nat :=
  Nat.add ec70991_6921_1_544 ec70991_6921_1_678

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_968 :
    Nat :=
  Nat.add ec70991_6921_1_505 ec70991_6921_1_689

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_970 :
    Nat :=
  Nat.add ec70991_6921_1_493 ec70991_6921_1_677

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_971 :
    Nat :=
  Nat.add ec70991_6921_1_597 ec70991_6921_1_612

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_978 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_915

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_985 :
    Nat :=
  Nat.add ec70991_6921_1_802 ec70991_6921_1_334

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_988 :
    Nat :=
  ec70991_6921_1_356 ec70991_6921_1_790

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_994 :
    Nat :=
  Nat.add ec70991_6921_1_793 ec70991_6921_1_334

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1000 :
    Nat :=
  Nat.add ec70991_6921_1_755 ec70991_6921_1_450

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1002 :
    Nat :=
  Nat.add ec70991_6921_1_624 ec70991_6921_1_628

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1007 :
    Nat :=
  ec70991_6921_1_356 ec70991_6921_1_788

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1008 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_6921_1_577 ec70991_6921_1_665 n

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1016 :
    Nat :=
  Nat.add ec70991_6921_1_711 ec70991_6921_1_519

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1024 :
    Nat :=
  ec70991_6921_1_81 ec70991_6921_1_959

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1030 :
    Nat :=
  Nat.add ec70991_6921_1_807 ec70991_6921_1_442

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1040 :
    Nat :=
  Nat.add ec70991_6921_1_797 ec70991_6921_1_442

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1048 :
    Nat :=
  Nat.add ec70991_6921_1_726 ec70991_6921_1_585

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1060 :
    Nat :=
  Nat.add ec70991_6921_1_742 ec70991_6921_1_561

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1083 :
    @LE.le.{0} Real Real.instLE ec70991_6921_1_248 ec70991_6921_1_155 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec70991_6921_1_248 ec70991_6921_1_155 ec70991_6921_1_779

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1095 :
    Nat :=
  Nat.add ec70991_6921_1_684 ec70991_6921_1_700

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1136 :
    Nat :=
  Nat.add ec70991_6921_1_700 ec70991_6921_1_700

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1192 :
    Nat :=
  Nat.add ec70991_6921_1_920 ec70991_6921_1_565

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1194 :
    Nat :=
  Nat.add ec70991_6921_1_949 ec70991_6921_1_502

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1195 :
    Nat :=
  Nat.add ec70991_6921_1_504 ec70991_6921_1_962

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1203 :
    Nat :=
  Nat.add ec70991_6921_1_971 ec70991_6921_1_533

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1219 :
    Nat :=
  Nat.add ec70991_6921_1_649 ec70991_6921_1_901

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1223 :
    Nat :=
  Nat.add ec70991_6921_1_653 ec70991_6921_1_903

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1228 :
    Nat :=
  Nat.add ec70991_6921_1_1002 ec70991_6921_1_500

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1229 :
    Nat :=
  ec70991_6921_1_476 ec70991_6921_1_1030

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1240 :
    Nat :=
  ec70991_6921_1_556 ec70991_6921_1_985

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1244 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_1192

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1245 :
    Nat :=
  Nat.add ec70991_6921_1_968 ec70991_6921_1_608

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1246 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_1194

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1247 :
    Nat :=
  ec70991_6921_1_43 ec70991_6921_1_1203

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1250 :
    Nat :=
  Nat.add ec70991_6921_1_957 ec70991_6921_1_603

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1271 :
    Nat :=
  ec70991_6921_1_605 ec70991_6921_1_994

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1279 :
    Nat :=
  ec70991_6921_1_19 ec70991_6921_1_1228

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1281 :
    @LE.le.{0} Real Real.instLE ec70991_6921_1_91 ec70991_6921_1_707 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70991_6921_1_707 ec70991_6921_1_91 ec70991_6921_1_827

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1307 :
    Nat :=
  ec70991_6921_1_605 ec70991_6921_1_1040

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1308 :
    Nat :=
  Nat.add ec70991_6921_1_630 ec70991_6921_1_1016

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1323 :
    Nat :=
  Nat.add ec70991_6921_1_1024 ec70991_6921_1_651

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1359 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_248 :=
  ec70991_6921_1_265 ec70991_6921_1_248 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70991_6921_1_248 ec70991_6921_1_155 ec70991_6921_1_779)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1427 :
    Nat :=
  Nat.add ec70991_6921_1_618 ec70991_6921_1_1095

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1441 :
    @LE.le.{0} Real Real.instLE ec70991_6921_1_699 ec70991_6921_1_155 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec70991_6921_1_699 ec70991_6921_1_155 ec70991_6921_1_939

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1445 :
    @LE.le.{0} Real Real.instLE ec70991_6921_1_155 ec70991_6921_1_699 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec70991_6921_1_699 ec70991_6921_1_155 ec70991_6921_1_939

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1464 :
    Nat :=
  ec70991_6921_1_81 ec70991_6921_1_1427

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1470 :
    Nat :=
  Nat.add ec70991_6921_1_660 ec70991_6921_1_1136

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1493 :
    Nat :=
  ec70991_6921_1_81 ec70991_6921_1_1470

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1549 :
    Nat :=
  Nat.add ec70991_6921_1_970 ec70991_6921_1_1048

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1551 :
    Nat :=
  Nat.add ec70991_6921_1_734 ec70991_6921_1_1247

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1562 :
    Nat :=
  Nat.add ec70991_6921_1_729 ec70991_6921_1_1246

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1571 :
    Nat :=
  Nat.add ec70991_6921_1_836 ec70991_6921_1_1195

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1613 :
    Nat :=
  Nat.add ec70991_6921_1_887 ec70991_6921_1_1244

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1680 :
    Nat :=
  Nat.add ec70991_6921_1_966 ec70991_6921_1_1279

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1690 :
    Nat :=
  Nat.add ec70991_6921_1_955 ec70991_6921_1_1308

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1722 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_699 :=
  ec70991_6921_1_265 ec70991_6921_1_699 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec70991_6921_1_1445

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1762 :
    Nat :=
  Nat.add ec70991_6921_1_1493 ec70991_6921_1_917

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1876 :
    @LE.le.{0} Real Real.instLE ec70991_6921_1_155 ec70991_6921_1_98 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec70991_6921_1_155 ec70991_6921_1_699 ec70991_6921_1_98 ec70991_6921_1_1445 ec70991_6921_1_858

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1968 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_98 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_6921_1_699 ec70991_6921_1_98 ec70991_6921_1_1722 ec70991_6921_1_858

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2013 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_6921_1_467 (ec70991_6921_1_1852 n) (ec70991_6921_1_1008 n)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_2019 :
    Nat :=
  Nat.add ec70991_6921_1_1464 ec70991_6921_1_1762

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3754 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_828 I ec_h0

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetLabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The target label

Choose the auxiliary t tuple so that the linear combination of the
Jacobian powers divides them all.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open Finset

lemma cancel_short {a b : ℤ} {r : ℝ} (ha : a ≠ 0) (h : Short r (a * b)) :
    Short r b := by
  refine le_trans ?_ h
  rw [norm_mul]
  apply le_mul_of_one_le_left (norm_nonneg _)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs ha

open MvPolynomial

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_7 :
    Real → Real :=
  fun (H : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_63 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_78 :
    ∀ (A : Type) (ec_h2 : Fintype.{0} A), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec9403_3318_1_3 A ec_h2)) :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec9403_3318_1_3 A ec_h2)).1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_83 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec9403_3318_1_63 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_96 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real ec9403_3318_1_61

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec9403_3318_1_70

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec9403_3318_1_73

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_123 :
    Real :=
  ec9403_3318_1_4 (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec9403_3318_1_70

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec9403_3318_1_68

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_138 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec9403_3318_1_96

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_139 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec9403_3318_1_96) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec9403_3318_1_96 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec9403_3318_1_96

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_152 :
    @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec9403_3318_1_96) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec9403_3318_1_96))) :=
  @Nat.cast_one.{0} Real ec9403_3318_1_96

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_170 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec9403_3318_1_121 A ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_172 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec9403_3318_1_126)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec9403_3318_1_126 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec9403_3318_1_126

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_176 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_178 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 549755813888) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_181 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec9403_3318_1_126 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec9403_3318_1_126)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec9403_3318_1_126

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_184 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec9403_3318_1_121 A ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_186 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_187 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2254848) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_188 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec9403_3318_1_126 (@Int.rawCast.{0} Real ec9403_3318_1_126 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec9403_3318_1_126

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_192 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2254849) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_195 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1127424) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_197 :
    ∀ (c : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_125 → @LE.le.{0} Real Real.instLE ec9403_3318_1_125 c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_200 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_3318_1_125

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_233 :
    ∀ {b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec9403_3318_1_123 b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec9403_3318_1_123 c :=
  @LE.le.trans.{0} Real Real.instPreorder ec9403_3318_1_123

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_278 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec9403_3318_1_126 (@Int.rawCast.{0} Real ec9403_3318_1_126 (Int.negOfNat (nat_lit 1))) (Int.negOfNat (nat_lit 1)) :=
  ec9403_3318_1_188 (Int.negOfNat (nat_lit 1))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_281 :
    ∀ (H : Real) {c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec9403_3318_1_123 H → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) H c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) ec9403_3318_1_123 c :=
  fun (H : Real) ↦ @ec9403_3318_1_233 H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_284 :
    Real :=
  ec9403_3318_1_182 (Int.negOfNat (nat_lit 9))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_302 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec9403_3318_1_245 (@Nat.rawCast.{0} Real ec9403_3318_1_245 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec9403_3318_1_245

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_339 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec9403_3318_1_131 ec9403_3318_1_70

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_351 :
    Real :=
  ec9403_3318_1_322 (nat_lit 10)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_352 :
    Real :=
  ec9403_3318_1_4 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec9403_3318_1_40)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_355 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_357 :
    Real :=
  ec9403_3318_1_322 (nat_lit 9)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_407 :
    @Eq.{1} Nat ec9403_3318_1_359 ec9403_3318_1_359 :=
  @rfl.{1} Nat ec9403_3318_1_359

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_440 :
    @Eq.{1} (Real → Real → Real) ec9403_3318_1_389 ec9403_3318_1_389 :=
  ec9403_3318_1_69 ec9403_3318_1_389

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_445 :
    @Eq.{1} Real (ec9403_3318_1_42 (ec9403_3318_1_29 ec9403_3318_1_138 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 7)))) (ec9403_3318_1_42 (ec9403_3318_1_29 ec9403_3318_1_138 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 7)))) :=
  @Eq.refl.{1} Real (ec9403_3318_1_42 (ec9403_3318_1_29 ec9403_3318_1_138 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 7))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_456 :
    Real → Real → Real :=
  ec9403_3318_1_67 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec9403_3318_1_126))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_482 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec9403_3318_1_126))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_486 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec9403_3318_1_389 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec9403_3318_1_126))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec9403_3318_1_126 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec9403_3318_1_126 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec9403_3318_1_126 (ec9403_3318_1_389 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec9403_3318_1_126 ec9403_3318_1_389

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_488 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_3318_1_472

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_492 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec9403_3318_1_96 ec9403_3318_1_123 (nat_lit 0) :=
  @ec9403_3318_1_139 ec9403_3318_1_123 (nat_lit 0) (@Nat.cast_zero.{0} Real ec9403_3318_1_96)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_493 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec9403_3318_1_107 ec9403_3318_1_122)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_501 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec9403_3318_1_493

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_505 :
    Real → Real :=
  ec9403_3318_1_389 ec9403_3318_1_284

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_509 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec9403_3318_1_493

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_510 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec9403_3318_1_493

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_512 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec9403_3318_1_493

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_514 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec9403_3318_1_488

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_516 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 39) ec9403_3318_1_493

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_531 :
    Real → Real :=
  ec9403_3318_1_389 ec9403_3318_1_351

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_539 :
    Real → Real :=
  ec9403_3318_1_389 ec9403_3318_1_356

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_544 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec9403_3318_1_472) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec9403_3318_1_472 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_550 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec9403_3318_1_356 ec9403_3318_1_356 → @Eq.{1} Prop (f ec9403_3318_1_356) (f ec9403_3318_1_356) :=
  @ec9403_3318_1_13 ec9403_3318_1_356 ec9403_3318_1_356

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_567 :
    @LE.le.{0} Real Real.instLE ec9403_3318_1_493 ec9403_3318_1_68 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec9403_3318_1_68 ec9403_3318_1_493 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_603 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec9403_3318_1_184 A ec_h2) ec9403_3318_1_510

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_607 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec9403_3318_1_493) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec9403_3318_1_125)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec9403_3318_1_493 ec9403_3318_1_125 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_608 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec9403_3318_1_200 ec9403_3318_1_516

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_610 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec9403_3318_1_126 ec9403_3318_1_356 (Int.ofNat (nat_lit 1)) :=
  @ec9403_3318_1_172 ec9403_3318_1_356 (nat_lit 1) (ec9403_3318_1_302 (nat_lit 1))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_641 :
    Real :=
  ec9403_3318_1_517 ec9403_3318_1_358

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_644 :
    Real :=
  ec9403_3318_1_505 ec9403_3318_1_358

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_653 :
    Real :=
  ec9403_3318_1_539 ec9403_3318_1_358

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_655 :
    Real :=
  ec9403_3318_1_531 ec9403_3318_1_358

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_662 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec9403_3318_1_644 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) ec9403_3318_1_644 :=
  ec9403_3318_1_14 ec9403_3318_1_644

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_673 :
    @Eq.{1} Real ec9403_3318_1_356 ec9403_3318_1_356 :=
  @Eq.symm.{1} Real ec9403_3318_1_356 ec9403_3318_1_356 (@rfl.{1} Real ec9403_3318_1_356)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_804 :
    @LE.le.{0} Real Real.instLE ec9403_3318_1_125 ec9403_3318_1_493 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec9403_3318_1_493 ec9403_3318_1_125 ec9403_3318_1_607

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_860 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec9403_3318_1_849 n)) (ec9403_3318_1_849 n) :=
  fun (n : Real) ↦ ec9403_3318_1_38 (ec9403_3318_1_849 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_882 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec9403_3318_1_493 :=
  ec9403_3318_1_197 ec9403_3318_1_493 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec9403_3318_1_804

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_920 :
    Real → Real :=
  fun (n : Real) ↦ ec9403_3318_1_531 (ec9403_3318_1_849 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1002 :
    @Eq.{1} Real (ec9403_3318_1_482 ec9403_3318_1_356) (@Int.rawCast.{0} Real ec9403_3318_1_126 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec9403_3318_1_482 ec9403_3318_1_356) (Int.negOfNat (nat_lit 1)) ec9403_3318_1_126 (@Mathlib.Meta.NormNum.isInt_neg.{0} Real ec9403_3318_1_126 ec9403_3318_1_482 ec9403_3318_1_356 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (@Eq.refl.{1} (Real → Real) ec9403_3318_1_482) ec9403_3318_1_610 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1023 :
    ∀ (n a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec9403_3318_1_358 (ec9403_3318_1_849 n)) (ec9403_3318_1_849 n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec9403_3318_1_358) (ec9403_3318_1_849 n)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ (ec9403_3318_1_849 n)) :=
  fun (n : Real) ↦ @Mathlib.Tactic.Ring.Common.add_pf_add_lt.{0} Real Real.instCommSemiring ec9403_3318_1_358 (ec9403_3318_1_849 n) (ec9403_3318_1_849 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1045 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) ec9403_3318_1_356 ec9403_3318_1_358)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) ec9403_3318_1_282 ec9403_3318_1_358) :=
  @ec9403_3318_1_58 ec9403_3318_1_356 ec9403_3318_1_358 ec9403_3318_1_282 ec9403_3318_1_358 ec9403_3318_1_1002 ec9403_3318_1_50

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_1183 :
    ∀ (n : Real), @Eq.{1} Real n (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec9403_3318_1_759 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (n : Real) ↦ @ec9403_3318_1_54 (ec9403_3318_1_759 n) n ec9403_3318_1_359 ec9403_3318_1_407 (@Eq.mpr.{0} (@Eq.{1} Real (ec9403_3318_1_759 n) (ec9403_3318_1_759 n)) (@Eq.{1} Real (ec9403_3318_1_759 n) (ec9403_3318_1_759 n)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec9403_3318_1_759 n) (ec9403_3318_1_759 n)) (@Eq.{1} Real (ec9403_3318_1_759 n) (ec9403_3318_1_759 n))) (ec9403_3318_1_550 (fun (_a : Real) ↦ @Eq.{1} Real (ec9403_3318_1_759 n) (ec9403_3318_1_691 n _a)) ec9403_3318_1_673)) (@Eq.refl.{1} Real (ec9403_3318_1_759 n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1503 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ ec9403_3318_1_170 A ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1504 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ ec9403_3318_1_121 A ec_h2

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gain at infinity

The product formula for the common divisor of the Jacobian powers
gives a strict weighted degree inequality if the volume estimate fails.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open OAI.NumberTheory.Transcendence.Arith Gauge
open Real (log)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ} {u : LabelData I A}

lemma log_short {z : ℤ} (hH : 0 < H) (hz : Short H z) : log z / H ≤ 1 := by
  rw [div_le_one hH]
  by_cases h : (z : ℝ) = 0
  · rw [h, Real.log_zero]; exact hH.le
  · rw [← Real.log_abs, Real.log_le_iff_le_exp (abs_pos.mpr h)]
    exact hz.abs_le

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_13 :
    ∀ (n : Real) (n_1 : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n_1) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n n_1)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n n_1)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n n_1)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n n_1) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_54 :
    ∀ (n : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv n)) (And (@LT.lt.{0} Real Real.instLT n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv n)) (@LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_60 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_163 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n)) :=
  fun (n : Real) ↦ (ec1702_3440_1_54 n).1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_165 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_176 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_60 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_182 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_183 :
    Real → Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_60 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_209 :
    ∀ (n : Real), @Eq.{1} Real (ec1702_3440_1_166 n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_166 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec1702_3440_1_166 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_225 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec1702_3440_1_60 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_230 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_60 n) → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_60 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_60 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_271 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec1702_3440_1_60 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_272 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec1702_3440_1_60 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_289 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec1702_3440_1_182

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_291 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec1702_3440_1_182

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_292 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_166 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_293 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_182 → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_182 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_182

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_297 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec1702_3440_1_165

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_308 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec1702_3440_1_167

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_322 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec1702_3440_1_295 I ec_h0) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_295 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec1702_3440_1_295 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_329 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_349 :
    ∀ (b : Real), (@LE.le.{0} Real Real.instLE ec1702_3440_1_306 b → False) → @LT.lt.{0} Real Real.instLT b ec1702_3440_1_306 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_360 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_364 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (y a b c : Real), @Eq.{1} Real (ec1702_3440_1_295 I ec_h0) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_295 I ec_h0) y) c :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec1702_3440_1_295 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_395 :
    @Eq.{1} Real ec1702_3440_1_306 ec1702_3440_1_306 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_396 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_295 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_410 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y a b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_295 I ec_h0) x) a → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_295 I ec_h0) y) b → @Eq.{1} Real x y → @Eq.{1} Real a b :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec1702_3440_1_295 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_416 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2472459) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_418 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_419 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4675) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_420 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_434 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2472448) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_436 :
    ∀ (n b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec1702_3440_1_306 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n ec1702_3440_1_306) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n c) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL n ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_440 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_295 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_441 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_444 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add n ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_446 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_447 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10625) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_449 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3303424) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_456 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3303423) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_465 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_471 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_475 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2093) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_477 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1345024) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_478 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_481 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1127424) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_483 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_485 :
    ∀ (c : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 → @LE.le.{0} Real Real.instLE ec1702_3440_1_306 c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_486 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_295 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_488 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_490 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_491 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2061) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_493 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_495 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8589934592) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_517 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_446 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec1702_3440_1_446 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec1702_3440_1_446

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_578 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_447

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_592 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_493

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_600 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_465

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_668 :
    Real :=
  @ec1702_3440_1_119 (@Zero.toOfNat0.{0} Real ec1702_3440_1_251)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_839 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_308 ec1702_3440_1_182

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_864 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec1702_3440_1_233)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec1702_3440_1_233)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec1702_3440_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec1702_3440_1_233) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (n : Real) ↦ (ec1702_3440_1_13 n ec1702_3440_1_233 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_865 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec1702_3440_1_220)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec1702_3440_1_220)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec1702_3440_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) n → @LE.le.{0} Real Real.instLE n (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec1702_3440_1_220) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (n : Real) ↦ (ec1702_3440_1_13 n ec1702_3440_1_220 (@Eq.refl.{1} Bool Bool.true)).2

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_892 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_895 :
    Real :=
  @ec1702_3440_1_119 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec1702_3440_1_148)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_897 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec1702_3440_1_220)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec1702_3440_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n)) :=
  fun (n : Real) ↦ (ec1702_3440_1_865 n).2.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_898 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec1702_3440_1_233)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec1702_3440_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n)) :=
  fun (n : Real) ↦ (ec1702_3440_1_864 n).2.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_963 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_396 I ec_h0 ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1043 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_451 n ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1069 :
    ∀ (n : Real), @Eq.{1} Real (ec1702_3440_1_1037 n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1037 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec1702_3440_1_1037 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1079 :
    ∀ (n y a b c : Real), @Eq.{1} Real (ec1702_3440_1_1037 n) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1037 n) y) c :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec1702_3440_1_1037 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1147 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1037 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1284 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_922 I ec_h0 ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1287 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1241 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1295 :
    ∀ (n : Real), And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec1702_3440_1_1241 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1241 n)))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1241 n) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec1702_3440_1_1241 n))) (And (@LT.lt.{0} Real Real.instLT (ec1702_3440_1_1241 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec1702_3440_1_1241 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1241 n) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec1702_3440_1_1241 n))) (@LE.le.{0} Real Real.instLE (ec1702_3440_1_1241 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec1702_3440_1_1241 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec1702_3440_1_1241 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1296 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1234 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1302 :
    ∀ (n : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv.{0} Real Real.instInv (ec1702_3440_1_1241 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1241 n))) :=
  fun (n : Real) ↦ (ec1702_3440_1_1295 n).1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1303 :
    ∀ (n : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1241 n) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec1702_3440_1_1241 n))) (And (@LT.lt.{0} Real Real.instLT (ec1702_3440_1_1241 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@Inv.inv.{0} Real Real.instInv (ec1702_3440_1_1241 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_1241 n) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec1702_3440_1_1241 n))) (@LE.le.{0} Real Real.instLE (ec1702_3440_1_1241 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@Inv.inv.{0} Real Real.instInv (ec1702_3440_1_1241 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (n : Real) ↦ (ec1702_3440_1_1295 n).2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1309 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1287 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1313 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1278 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1332 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec1702_3440_1_1247

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1342 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec1702_3440_1_221 ec1702_3440_1_305)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1349 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec1702_3440_1_1296 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1353 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec1702_3440_1_1287 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1360 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec1702_3440_1_1342

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1364 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec1702_3440_1_1342

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1372 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 19) ec1702_3440_1_1342

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1373 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1315 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1378 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec1702_3440_1_1332

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1381 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec1702_3440_1_1342

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1393 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec1702_3440_1_1342

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1395 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec1702_3440_1_1342

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1401 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec1702_3440_1_1342

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1404 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 524288) (ec1702_3440_1_1315 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1407 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 33) ec1702_3440_1_1342

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1416 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec1702_3440_1_466) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec1702_3440_1_306)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec1702_3440_1_466 ec1702_3440_1_306 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec1702_3440_1_221)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1471 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec1702_3440_1_1373 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1503 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_1332 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_60 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_1332 (ec1702_3440_1_60 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1508 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec1702_3440_1_1247) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec1702_3440_1_1247 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1519 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_466 (ec1702_3440_1_1227 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1554 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_165 → @LE.le.{0} Real Real.instLE ec1702_3440_1_165 ec1702_3440_1_1332 → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_1332 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_165 ec1702_3440_1_1332

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1578 :
    ∀ (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1527 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec1702_3440_1_1527 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec1702_3440_1_1527 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1581 :
    ∀ (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec1702_3440_1_1527 n)) (ec1702_3440_1_1527 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec1702_3440_1_1527 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1587 :
    @LE.le.{0} Real Real.instLE ec1702_3440_1_1342 ec1702_3440_1_167 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec1702_3440_1_167 ec1702_3440_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1661 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec1702_3440_1_1247) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec1702_3440_1_306)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec1702_3440_1_1247 ec1702_3440_1_306 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1671 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec1702_3440_1_1628 I ec_h0) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1628 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec1702_3440_1_1628 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1675 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (y a b c : Real), @Eq.{1} Real (ec1702_3440_1_1628 I ec_h0) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1628 I ec_h0) y) c :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec1702_3440_1_1628 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1697 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1598 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1705 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Inv.inv.{0} Real Real.instInv (ec1702_3440_1_1241 n)) :=
  fun (n : Real) ↦ (ec1702_3440_1_1303 n).2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules n ec1702_3440_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 3))).1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1706 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec1702_3440_1_1342) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec1702_3440_1_306)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec1702_3440_1_1342 ec1702_3440_1_306 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1711 :
    Real :=
  ec1702_3440_1_592 ec1702_3440_1_1393

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1715 :
    Real :=
  ec1702_3440_1_592 ec1702_3440_1_1364

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1716 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_1628 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1720 :
    Real :=
  ec1702_3440_1_592 ec1702_3440_1_1407

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1774 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_922 I ec_h0 (ec1702_3440_1_1315 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1780 :
    Real → Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1771 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1805 :
    ∀ (n : Real), @Eq.{1} Real (ec1702_3440_1_1771 n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1771 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec1702_3440_1_1771 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1995 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_329 (ec1702_3440_1_1771 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2048 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2008 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2078 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec1702_3440_1_2067 I ec_h0)) (ec1702_3440_1_2067 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec1702_3440_1_2067 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2086 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_2067 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) (ec1702_3440_1_2067 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec1702_3440_1_2067 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2141 :
    ∀ (n : Real), @Eq.{1} Real (ec1702_3440_1_2137 n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_2137 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec1702_3440_1_2137 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2145 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1373 n) ec1702_3440_1_1372

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2216 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real), @Eq.{1} Real (ec1702_3440_1_2190 I ec_h0 n) (ec1702_3440_1_2190 I ec_h0 n) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_2190 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2226 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2137 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2227 :
    ∀ (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (ec1702_3440_1_2153 n)) (ec1702_3440_1_2153 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec1702_3440_1_2153 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2333 :
    @LE.le.{0} Real Real.instLE ec1702_3440_1_165 ec1702_3440_1_1332 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec1702_3440_1_1332 ec1702_3440_1_165 ec1702_3440_1_1508

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2376 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_396 I ec_h0 (ec1702_3440_1_2190 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2389 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_451 n (ec1702_3440_1_2153 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2440 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_466 :=
  ec1702_3440_1_485 ec1702_3440_1_466 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec1702_3440_1_466 ec1702_3440_1_306 ec1702_3440_1_1416)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2573 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_2356 n ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2585 :
    @LE.le.{0} Real Real.instLE ec1702_3440_1_1342 ec1702_3440_1_306 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec1702_3440_1_1342 ec1702_3440_1_306 ec1702_3440_1_1706

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2599 :
    @LE.le.{0} Real Real.instLE ec1702_3440_1_306 ec1702_3440_1_1342 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec1702_3440_1_1342 ec1702_3440_1_306 ec1702_3440_1_1706

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2644 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec1702_3440_1_2562 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2848 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_922 I ec_h0 (ec1702_3440_1_2573 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2919 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1780 n (ec1702_3440_1_2008 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2980 :
    ∀ (n : Real), @Eq.{1} Real (ec1702_3440_1_2959 n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_2959 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec1702_3440_1_2959 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3078 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_1342 :=
  ec1702_3440_1_485 ec1702_3440_1_1342 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec1702_3440_1_2599

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3125 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_1780 n (ec1702_3440_1_2562 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3204 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real), @Eq.{1} Real (ec1702_3440_1_3196 I ec_h0 n) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_3196 I ec_h0 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec1702_3440_1_3196 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3308 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_3258 I ec_h0 n ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3367 :
    @LE.le.{0} Real Real.instLE ec1702_3440_1_306 ec1702_3440_1_167 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec1702_3440_1_306 ec1702_3440_1_1342 ec1702_3440_1_167 ec1702_3440_1_2599 ec1702_3440_1_1587

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3557 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_167 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_1342 ec1702_3440_1_167 ec1702_3440_1_3078 ec1702_3440_1_1587

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4035 :
    ∀ (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1771 n) n) (ec1702_3440_1_2389 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec1702_3440_1_1771 n) n (ec1702_3440_1_2153 n) (ec1702_3440_1_1043 n) (ec1702_3440_1_2389 n) (ec1702_3440_1_1805 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR n (ec1702_3440_1_2153 n) ec1702_3440_1_306 (ec1702_3440_1_2153 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec1702_3440_1_2153 n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6577 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_1628 I ec_h0

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6578 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec1702_3440_1_1628 I ec_h0) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1628 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_1671 I ec_h0

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6579 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_2067 I ec_h0

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_ChartModels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spreading the coefficient list

We plan to apply `ImplicitWittTransition` to rational coordinate changes, using the coefficient
field `Frac ((ZMod p)[x])`, with an appropriate finite set of cost generators. Here we
prepare those generators (including the entries for a Gaussian reduction). We need
uniformity of constants as p grows, so work first with fractions over the integers,
specializing all data at large p.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

section clearing
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

/-- All elements of bounded cost admit simultaneous clearing (from coefficient fractions
to polynomials) with linear degree loss. -/
@[expose] def Clears (u : MvPolynomial I k →ₐ[k] R)
    (G : Finset R) (d : ℕ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ q : R, q ≠ 0 ∧ ∀ a ∈ cost k G t,
    ∃ P, u P = q * a ∧ (P.totalDegree : ℝ) ≤ d * t

end clearing

open Filter

open scoped nonZeroDivisors

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartComplexity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chart generators of bounded degree

Gaussian elimination gives short factorizations into elementary matrices.
Each step contributes at most two fractional generators and increases
the bound on numerator and denominator degrees by a factor of three.
The product of the denominators clears the whole family of generators.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
  {u : MvPolynomial I k →ₐ[k] K} {d e : ℕ}

/-! ## Low-degree fractions -/

/-! ## Bounded generators -/

variable {c c' : ℕ} {b : ℝ}

namespace HasBoundedGenerators

variable {P P' : Finset K → Prop}

lemma family {A : Type} [Fintype A] {Q : A → Finset K → Prop} (h : ∀ a, HasBoundedGenerators u d c (Q a)) :
    HasBoundedGenerators u d (Fintype.card A * c) (fun G => ∀ a, Q a G) := by
  classical
  choose s hl hs hQ using h
  refine ⟨Finset.univ.biUnion s, Finset.card_biUnion_le_card_mul _ _ _ (fun a _ => hl a),
    ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hx
    exact hs a x ha
  · exact fun G hsub a => hQ a G fun _ hx =>
      hsub (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hx⟩)

end HasBoundedGenerators

/-! ## Degree growth under elementary row operations -/

/-! ## Putting the charts together -/

open Filter

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelLifts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small lifts of labels

Given a valid point u and a prime ℓ not dividing Z(x), reduce the x
(and the t) entries mod ℓ^(m+1) and lift to representatives of small
size. At this new x', the values N(x')/Z(x') needn't be integers.
This is the reason for the homogenizing entry w: we can lift it to a
multiple of Z(x'), so that w'·N(x')/Z(x') is integral.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open MvPolynomial
open Real (exp log)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n r : ℝ} {u : LabelData I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_11 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_20 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec23433_2402_1_56

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec23433_2402_1_44

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_87 :
    Nat → Real :=
  fun (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_51 ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec23433_2402_1_46

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_112 :
    ∀ (c : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_83 → @LE.le.{0} Real Real.instLE ec23433_2402_1_83 c → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23433_2402_1_83

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_113 :
    Nat → Real :=
  fun (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_87 ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec23433_2402_1_83

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_147 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec23433_2402_1_120 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec23433_2402_1_120 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec23433_2402_1_120

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23433_2402_1_86 ec23433_2402_1_46

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_187 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_204 :
    Real → Nat → Real :=
  fun (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec23433_2402_1_192 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_212 :
    ∀ (r : Real) (ℓ : Nat), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_192 r ℓ) → @LE.le.{0} Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_192 r ℓ) :=
  fun (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23433_2402_1_192 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_213 :
    Real → Nat → Real :=
  fun (r : Real) (ℓ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23433_2402_1_192 r ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_245 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23433_2402_1_236

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_247 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec23433_2402_1_236

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_248 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23433_2402_1_235

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_253 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec23433_2402_1_235

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_256 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec23433_2402_1_253

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_258 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec23433_2402_1_248

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_260 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec23433_2402_1_253

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_273 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec23433_2402_1_119) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec23433_2402_1_83)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec23433_2402_1_119 ec23433_2402_1_83 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec23433_2402_1_78)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_285 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec23433_2402_1_236) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec23433_2402_1_236 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_312 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec23433_2402_1_236) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 10) ec23433_2402_1_83)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec23433_2402_1_236 ec23433_2402_1_83 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_334 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec23433_2402_1_253) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec23433_2402_1_83)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec23433_2402_1_253 ec23433_2402_1_83 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1141 :
    Real → Nat → Real :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_213 r ℓ

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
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
@[reducible] noncomputable def ec76064_1669_1_17 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_21 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_42 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_1669_1_20 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1669_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec76064_1669_1_20

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1669_1_20

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1669_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_48 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1669_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1669_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) ec76064_1669_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1669_1_47

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1669_1_43

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_80 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1669_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) ec76064_1669_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) ec76064_1669_1_47

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_89 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_1669_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec76064_1669_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec76064_1669_1_43

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) ec76064_1669_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1669_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_121 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec76064_1669_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec76064_1669_1_71

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_158 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55968))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) (nat_lit 1)) :=
  ec76064_1669_1_17 ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118600) (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118600))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_179 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec76064_1669_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end


