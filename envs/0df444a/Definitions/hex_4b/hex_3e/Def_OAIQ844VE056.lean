-- Prove2me | Definitions.hex_4b.hex_3e.Def_OAIQ844VE056
-- name    : OAIQ844VE056
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:05:08.51884+00:00
-- url     : https://prove2.me/theorems/4b3e9a17-99ab-5922-bda8-77492eb60e71
-- title:
--   Definitions bundle OAIQ844VE056 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 289 declarations of OpenAI's Lean: 53 definitions and 236 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_216`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_219`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_232`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_244`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_277`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_279`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_290`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_291`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_298`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_301`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_310`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_314`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_315`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_321`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_331`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_336`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_339`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_345`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_355`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_367`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_377`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_391`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_402`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_412`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_446`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_447`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_480`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_497`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_503`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_512`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_515`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_519`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_522`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_531`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_542`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_554`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_560`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_565`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_589`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_593` and 13 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_LabelBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelBounds.lean), [`Transcendence_Arith_Gauge_Basic`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Gauge/Basic.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean), [`Transcendence_Arith_Scl_Search`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Search.lean), [`Transcendence_Eff_DataOps`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/DataOps.lean), [`Vojta_Geometry_Jacobian_WittRetraction`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/WittRetraction.lean).
--
--   **Imports.** It imports the published bundle `Def_VojtaEffective`; the bundles `OAIQ844VE022`, `OAIQ844VE023`, `OAIQ844VE027`, `OAIQ844VE028`, `OAIQ844VE029`, `OAIQ844VE030` and `OAIQ844VE031` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE084`, `OAIQ844VE085`, `OAIQ844VE086`, `OAIQ844VE087`, `OAIQ844VE088`, `OAIQ844VE089`, `OAIQ844VE090`, `OAIQ844VE092`, `OAIQ844VE094`, `OAIQ844VE095` and `OAIQ844VE098`.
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
import Mathlib.Computability.PartrecCode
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
import Definitions.hex_a8.hex_3e.Def_VojtaEffective
import Definitions.hex_f1.hex_2b.Def_OAIQ844VE022
import Definitions.hex_6f.hex_3b.Def_OAIQ844VE023
import Definitions.hex_a4.hex_37.Def_OAIQ844VE027
import Definitions.hex_0c.hex_9c.Def_OAIQ844VE028
import Definitions.hex_70.hex_1f.Def_OAIQ844VE029
import Definitions.hex_7e.hex_c1.Def_OAIQ844VE030
import Definitions.hex_17.hex_d9.Def_OAIQ844VE031

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_WittRetraction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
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

lemma expandZ (g : MvPolynomial σ ℤ) :
    expandW (map (algebraMap ℤ (W p s k)) g) = aeval wx g := by
  rw [expandW, eval₂Hom_map_hom, aeval_eq_eval₂Hom]
  rw [Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ _)]

variable [NeZero s]

variable (p s) in
/-- Base-slot evaluation of an integer polynomial. -/
@[expose] def basePoly : MvPolynomial σ ℤ →ₐ[ℤ] P :=
  aeval fun i => X (i, 0)

lemma basePoly_def (g : MvPolynomial σ ℤ) :
    basePoly p s g = W.base (p := p) (aeval wx g) := by
  rw [zmap]; simp_rw [base_wx]; rfl

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Basic gauge calculus
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}

/-! ## Archimedean losses -/

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

section

variable [Laws P] {f g : P → ℝ}

lemma Light.sub (hf : Light f) (hg : Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

end

section

variable [Laws P] {f g : P → ℝ} {a b : ℝ}

theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩

end

/-! ## Local seminorms -/

/-! ## Local gauges -/

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

theorem L_lt (hx : 0 < x) (h : x < y) : L b x < L b y := by
  rw [L_eq, L_eq]
  exact (div_lt_div_iff_of_pos_right (den_pos b)).mpr (Real.log_lt_log hx h)

theorem compareLt (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) < swell n (sgn sy y)) :
    amount b m x < amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans h))]
  exact L_lt h0 h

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
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem liftLt (b : Bool) (x y : ℝ) (h : x < y) (p : 0 < x) : Rules.L b x < Rules.L b y :=
  Rules.compareLt b false false 0 0 x y p h

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat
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

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_216 :
    Nat :=
  ec70991_4962_1_209 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_219 :
    Nat :=
  ec70991_4962_1_207 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_232 :
    Nat :=
  ec70991_4962_1_209 ec70991_4962_1_45

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_244 :
    Nat :=
  ec70991_4962_1_209 ec70991_4962_1_64

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_277 :
    Nat :=
  ec70991_4962_1_269 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_279 :
    Nat :=
  ec70991_4962_1_273 (nat_lit 1)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_290 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_4962_1_54 n ec70991_4962_1_243

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_291 :
    Nat :=
  ec70991_4962_1_269 ec70991_4962_1_14

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_298 :
    Nat :=
  ec70991_4962_1_273 ec70991_4962_1_14

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_301 :
    Nat :=
  ec70991_4962_1_207 ec70991_4962_1_157

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_310 :
    Nat :=
  ec70991_4962_1_209 ec70991_4962_1_177

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_314 :
    Nat :=
  ec70991_4962_1_269 ec70991_4962_1_68

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_315 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_4962_1_298

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_321 :
    Nat :=
  ec70991_4962_1_207 ec70991_4962_1_177

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_331 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_4962_1_314

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_336 :
    Nat :=
  ec70991_4962_1_207 ec70991_4962_1_185

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_339 :
    Nat :=
  ec70991_4962_1_209 ec70991_4962_1_185

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_345 :
    Nat :=
  ec70991_4962_1_25 ec70991_4962_1_315

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_355 :
    Nat :=
  ec70991_4962_1_273 ec70991_4962_1_136

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_367 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_4962_1_355

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_377 :
    Nat :=
  ec70991_4962_1_269 ec70991_4962_1_142

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_391 :
    Nat :=
  ec70991_4962_1_273 ec70991_4962_1_173

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_402 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_367

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_412 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_4962_1_391

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_446 :
    Nat :=
  ec70991_4962_1_273 ec70991_4962_1_221

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_447 :
    Nat :=
  Nat.add ec70991_4962_1_232 ec70991_4962_1_244

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_480 :
    Nat :=
  Nat.add ec70991_4962_1_339 ec70991_4962_1_216

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_497 :
    Nat :=
  Nat.add ec70991_4962_1_301 ec70991_4962_1_310

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_503 :
    Nat :=
  ec70991_4962_1_24 ec70991_4962_1_497

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_512 :
    Nat :=
  Nat.add ec70991_4962_1_291 ec70991_4962_1_391

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_515 :
    Nat :=
  Nat.add ec70991_4962_1_331 ec70991_4962_1_377

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_519 :
    Nat :=
  ec70991_4962_1_25 ec70991_4962_1_512

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_522 :
    Nat :=
  Nat.add ec70991_4962_1_277 ec70991_4962_1_446

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_531 :
    Nat :=
  ec70991_4962_1_17 ec70991_4962_1_522

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_542 :
    Nat :=
  Nat.add ec70991_4962_1_336 ec70991_4962_1_447

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_554 :
    Nat :=
  ec70991_4962_1_24 ec70991_4962_1_542

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_560 :
    Nat :=
  Nat.add ec70991_4962_1_321 ec70991_4962_1_480

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_565 :
    Nat :=
  ec70991_4962_1_24 ec70991_4962_1_560

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_589 :
    Nat :=
  Nat.add ec70991_4962_1_515 ec70991_4962_1_279

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_593 :
    Nat :=
  ec70991_4962_1_17 ec70991_4962_1_589

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_615 :
    Nat :=
  Nat.add ec70991_4962_1_402 ec70991_4962_1_519

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_616 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec70991_4962_1_44))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real ec70991_4962_1_44)) (ec70991_4962_1_252 I A C) r) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @mul_nonneg.{0} Real ec70991_4962_1_44 (ec70991_4962_1_252 I A C) r Real.instPreorder ec70991_4962_1_70 (@sq_nonneg.{0} Real Real.semiring Real.linearOrder (@AddGroup.existsAddOfLE.{0} Real Real.instAddGroup (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder))))))) ec70991_4962_1_70 (@IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid) (ec70991_4962_1_96 I A C)) (@LE.le.trans.{0} Real Real.instPreorder (ec70991_4962_1_6 (@Zero.toOfNat0.{0} Real ec70991_4962_1_72)) ec70991_4962_1_74 r (@zero_le_one.{0} Real ec70991_4962_1_72 Real.instOne (@Preorder.toLE.{0} Real Real.instPreorder) Real.instZeroLEOneClass) (ec70991_4962_1_121 r n I ec_h0 A ec_h1 C h))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_642 :
    Nat :=
  Nat.add ec70991_4962_1_345 ec70991_4962_1_615

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_655 :
    Nat :=
  Nat.add ec70991_4962_1_565 ec70991_4962_1_554

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_659 :
    Nat :=
  Nat.add ec70991_4962_1_531 ec70991_4962_1_593

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_676 :
    Nat :=
  Nat.add ec70991_4962_1_503 ec70991_4962_1_655

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_683 :
    Nat :=
  Nat.add ec70991_4962_1_629 ec70991_4962_1_620

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_776 :
    Nat :=
  Nat.add ec70991_4962_1_682 ec70991_4962_1_720

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_782 :
    Nat :=
  Nat.add ec70991_4962_1_687 ec70991_4962_1_775

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_820 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) ec70991_4962_1_45 (ec70991_4962_1_442 r n I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_702 r n I ec_h0 A C ec70991_4962_1_45 (ec70991_4962_1_182 n I ec_h0) (ec70991_4962_1_442 r n I A C) (ec70991_4962_1_811 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_865 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_4962_1_77 ec70991_4962_1_47)) (Nat.add ec70991_4962_1_331 ec70991_4962_1_377) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_729 r n I A C ec70991_4962_1_77 ec70991_4962_1_47 ec70991_4962_1_331 ec70991_4962_1_377 (ec70991_4962_1_731 r n I A C ec70991_4962_1_50 ec70991_4962_1_314 (nat_lit 1) (ec70991_4962_1_727 r n I A C ec70991_4962_1_68 ec70991_4962_1_50 ec70991_4962_1_227 (ec70991_4962_1_835 r n I A C))) (ec70991_4962_1_727 r n I A C ec70991_4962_1_142 ec70991_4962_1_47 (ec70991_4962_1_510 I A C) (ec70991_4962_1_823 r n I A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_866 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) (Nat.mul (Nat.succ (nat_lit 2037)) ec70991_4962_1_512) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_730 r n I A C ec70991_4962_1_512 Bool.false (nat_lit 2037) (ec70991_4962_1_732 r n I A C ec70991_4962_1_74 ec70991_4962_1_229 ec70991_4962_1_291 ec70991_4962_1_391 (ec70991_4962_1_727 r n I A C ec70991_4962_1_14 ec70991_4962_1_74 ec70991_4962_1_115 (ec70991_4962_1_836 r n I A C)) (ec70991_4962_1_824 r n I A C) ec70991_4962_1_325)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_875 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) (ec70991_4962_1_118 r n) r → False :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (a : @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) (ec70991_4962_1_118 r n) r) ↦ @Mathlib.Tactic.Linarith.lt_irrefl.{0} Real Real.instPreorder ec70991_4962_1_75 (@Eq.mp.{0} (@LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec70991_4962_1_872 r n) ec70991_4962_1_166) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) ec70991_4962_1_75 ec70991_4962_1_166) (@ec70991_4962_1_15 (ec70991_4962_1_872 r n) ec70991_4962_1_75 (fun (_a : Real) ↦ @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) _a ec70991_4962_1_166) (@Mathlib.Tactic.Ring.of_eq.{1} Real (ec70991_4962_1_872 r n) ec70991_4962_1_75 ec70991_4962_1_161 (@ec70991_4962_1_12 (ec70991_4962_1_617 r n) (ec70991_4962_1_594 n) (ec70991_4962_1_354 n) (ec70991_4962_1_596 n) ec70991_4962_1_161 (@ec70991_4962_1_12 ec70991_4962_1_545 ec70991_4962_1_363 (ec70991_4962_1_874 r n) (ec70991_4962_1_544 n) (ec70991_4962_1_594 n) (@Mathlib.Tactic.Ring.Common.mul_congr.{0} Real Real.instCommSemiring ec70991_4962_1_426 ec70991_4962_1_376 ec70991_4962_1_275 ec70991_4962_1_356 ec70991_4962_1_363 (@ec70991_4962_1_22 ec70991_4962_1_426 (nat_lit 10) (@ec70991_4962_1_92 ec70991_4962_1_426 (nat_lit 10) ec70991_4962_1_198)) (@Mathlib.Tactic.Ring.Common.neg_congr.{0} Real Real.commRing ec70991_4962_1_180 (ec70991_4962_1_260 ec70991_4962_1_161) ec70991_4962_1_356 (@ec70991_4962_1_22 ec70991_4962_1_180 (nat_lit 1) (@ec70991_4962_1_92 ec70991_4962_1_180 (nat_lit 1) (@Nat.cast_one.{0} Real ec70991_4962_1_61))) (@ec70991_4962_1_37 ec70991_4962_1_159 ec70991_4962_1_161 ec70991_4962_1_139 ec70991_4962_1_161 ec70991_4962_1_639 ec70991_4962_1_27)) (@Mathlib.Tactic.Ring.Common.add_mul.{0} Real Real.instCommSemiring ec70991_4962_1_160 ec70991_4962_1_161 ec70991_4962_1_356 ec70991_4962_1_363 ec70991_4962_1_161 ec70991_4962_1_363 (@Mathlib.Tactic.Ring.Common.mul_add.{0} Real Real.instCommSemiring ec70991_4962_1_160 ec70991_4962_1_139 ec70991_4962_1_161 ec70991_4962_1_138 ec70991_4962_1_161 ec70991_4962_1_363 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec70991_4962_1_175 ec70991_4962_1_160 ec70991_4962_1_139) (Int.negOfNat (nat_lit 10)) ec70991_4962_1_83 (@Mathlib.Meta.NormNum.isInt_mul.{0} Real ec70991_4962_1_83 ec70991_4962_1_208 ec70991_4962_1_160 ec70991_4962_1_139 (Int.ofNat (nat_lit 10)) (Int.negOfNat (nat_lit 1)) (Int.negOfNat (nat_lit 10)) (ec70991_4962_1_48 ec70991_4962_1_208) ec70991_4962_1_340 ec70991_4962_1_140 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 10))))) (@Mathlib.Tactic.Ring.Common.mul_zero.{0} Real Real.instCommSemiring ec70991_4962_1_160) ec70991_4962_1_388) (@Mathlib.Tactic.Ring.Common.zero_mul.{0} Real Real.instCommSemiring ec70991_4962_1_356) ec70991_4962_1_388)) (@ec70991_4962_1_10 (ec70991_4962_1_871 r n) (ec70991_4962_1_873 r n) r (ec70991_4962_1_539 r) (ec70991_4962_1_544 n) (@ec70991_4962_1_12 r (ec70991_4962_1_539 r) n (ec70991_4962_1_544 n) (ec70991_4962_1_873 r n) (ec70991_4962_1_779 r) (ec70991_4962_1_780 n) (ec70991_4962_1_656 n (ec70991_4962_1_484 r) (ec70991_4962_1_552 n))) (ec70991_4962_1_779 r) (@ec70991_4962_1_3 (ec70991_4962_1_873 r n) (ec70991_4962_1_539 r) (ec70991_4962_1_176 (ec70991_4962_1_475 r) ec70991_4962_1_161) (ec70991_4962_1_544 n) (@ec70991_4962_1_37 (ec70991_4962_1_484 r) ec70991_4962_1_161 (ec70991_4962_1_475 r) ec70991_4962_1_161 (@ec70991_4962_1_23 r ec70991_4962_1_162 ec70991_4962_1_159 ec70991_4962_1_139 ec70991_4962_1_639) ec70991_4962_1_27) (@ec70991_4962_1_5 (ec70991_4962_1_484 r) (ec70991_4962_1_544 n) (ec70991_4962_1_475 r) ec70991_4962_1_161 (ec70991_4962_1_544 n) (ec70991_4962_1_265 r ec70991_4962_1_162 ec70991_4962_1_646) (ec70991_4962_1_16 (ec70991_4962_1_544 n))))) (ec70991_4962_1_656 n ec70991_4962_1_138 (ec70991_4962_1_552 n))) (@ec70991_4962_1_10 ec70991_4962_1_211 ec70991_4962_1_376 n (ec70991_4962_1_544 n) (ec70991_4962_1_596 n) (@ec70991_4962_1_22 ec70991_4962_1_211 (nat_lit 10) ec70991_4962_1_440) (ec70991_4962_1_780 n) (@ec70991_4962_1_3 ec70991_4962_1_376 (ec70991_4962_1_544 n) (ec70991_4962_1_535 n) (ec70991_4962_1_596 n) (@ec70991_4962_1_37 (ec70991_4962_1_485 n) ec70991_4962_1_161 (ec70991_4962_1_474 n) ec70991_4962_1_161 (@ec70991_4962_1_23 n ec70991_4962_1_162 ec70991_4962_1_159 ec70991_4962_1_139 ec70991_4962_1_639) ec70991_4962_1_27) (@ec70991_4962_1_188 (ec70991_4962_1_535 n) (ec70991_4962_1_535 n) ec70991_4962_1_160 (ec70991_4962_1_18 (ec70991_4962_1_535 n))))) (@ec70991_4962_1_5 ec70991_4962_1_138 (ec70991_4962_1_544 n) ec70991_4962_1_160 (ec70991_4962_1_535 n) ec70991_4962_1_161 (@ec70991_4962_1_110 (ec70991_4962_1_247 ec70991_4962_1_160) (nat_lit 0) (@ec70991_4962_1_237 ec70991_4962_1_138 ec70991_4962_1_160 (Int.negOfNat (nat_lit 10)) (Int.ofNat (nat_lit 10)) (Int.ofNat (nat_lit 0)) ec70991_4962_1_195 (ec70991_4962_1_112 (Int.negOfNat (nat_lit 10))) ec70991_4962_1_340 ec70991_4962_1_51)) (@ec70991_4962_1_5 (ec70991_4962_1_485 n) ec70991_4962_1_161 (ec70991_4962_1_474 n) ec70991_4962_1_161 ec70991_4962_1_161 (ec70991_4962_1_265 n ec70991_4962_1_162 ec70991_4962_1_646) (ec70991_4962_1_18 ec70991_4962_1_161)))) (@Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring ec70991_4962_1_75 ec70991_4962_1_238))) (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing (ec70991_4962_1_56 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec70991_4962_1_39)) ec70991_4962_1_495 (ec70991_4962_1_874 r n)) (ec70991_4962_1_354 n) ec70991_4962_1_166 (@Mathlib.Tactic.Linarith.add_neg.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing ec70991_4962_1_495 (ec70991_4962_1_874 r n) (@Mathlib.Tactic.Linarith.mul_neg.{0} Real Real.instRing Real.partialOrder Real.instIsStrictOrderedRing ec70991_4962_1_275 ec70991_4962_1_211 (@neg_neg_of_pos.{0} Real Real.instAddCommGroup Real.partialOrder Real.instIsOrderedAddMonoid ec70991_4962_1_180 (@Mathlib.Tactic.Linarith.zero_lt_one.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing)) (@Mathlib.Meta.NormNum.isNat_lt_true.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing (@FloorSemiring.instCharZero.{0} Real ec70991_4962_1_21 Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing)) ec70991_4962_1_75 ec70991_4962_1_211 (nat_lit 0) (nat_lit 10) ec70991_4962_1_238 ec70991_4962_1_440 (@Eq.refl.{1} Bool Bool.false))) (@Mathlib.Tactic.Linarith.sub_neg_of_lt.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing (ec70991_4962_1_871 r n) r a)) (@Mathlib.Tactic.Linarith.sub_nonpos_of_le.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing ec70991_4962_1_211 n (ec70991_4962_1_120 r n I ec_h0 A ec_h1 C h))))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_876 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) r (ec70991_4962_1_118 r n) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @le_of_not_gt.{0} Real Real.linearOrder r (ec70991_4962_1_118 r n) (ec70991_4962_1_875 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_878 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n r p → @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n (ec70991_4962_1_118 r n) p :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) (hp : @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n r p) ↦ @OAI.NumberTheory.Transcendence.Arith.IntMvSize.mono.{0} I n r n (ec70991_4962_1_118 r n) p hp (@le_rfl.{0} Real Real.instPreorder n) (ec70991_4962_1_876 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_879 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n r p → ∀ {x : I → Int}, @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_327 r I A C) → (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_4962_1_327 r I A C) (x i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (ec70991_4962_1_118 r n)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C))) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring x) p) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) (hp : @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n r p) ↦ @ec70991_4962_1_451 r n I ec_h0 A C p (ec70991_4962_1_878 r n I ec_h0 A ec_h1 C h p hp)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_880 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (x : I → Int) (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n r p → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_327 r I A C) → (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_4962_1_327 r I A C) (x i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (ec70991_4962_1_118 r n)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C))) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring x) p) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (x : I → Int) (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) (hp : @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n r p) ↦ @ec70991_4962_1_879 r n I ec_h0 A ec_h1 C h p hp x

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_884 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (x : I → Int) (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n r p → (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_4962_1_327 r I A C) (x i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (ec70991_4962_1_118 r n)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C))) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring x) p) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (x : I → Int) (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) (hp : @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n r p) ↦ ec70991_4962_1_880 r n I ec_h0 A ec_h1 C h x p hp (ec70991_4962_1_616 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_885 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (x : I → Int) (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n r p → (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (x i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (ec70991_4962_1_118 r n)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C))) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring x) p) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (x : I → Int) (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) (hp : @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n r p) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (x i)) ↦ ec70991_4962_1_884 r n I ec_h0 A ec_h1 C h x p hp hx

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_887 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) ec70991_4962_1_53 ec70991_4962_1_279 → @Eq.{1} Real ec70991_4962_1_53 ec70991_4962_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) (Nat.add ec70991_4962_1_515 ec70991_4962_1_279) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_732 r n I A C ec70991_4962_1_155 ec70991_4962_1_53 ec70991_4962_1_515 ec70991_4962_1_279 (ec70991_4962_1_865 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_892 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → ∀ (x : I → Int) (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n r p → (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (x i)) → @LE.le.{0} Real Real.instLE (ec70991_4962_1_533 r n I ec_h0 A C) (ec70991_4962_1_324 r I A C) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_4962_1_324 r I A C) (ec70991_4962_1_518 I x p) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (x : I → Int) (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) (hp : @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n r p) (hx : ∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) r) (x i)) ↦ @ec70991_4962_1_608 r n I ec_h0 A C (ec70991_4962_1_518 I x p) (ec70991_4962_1_885 r n I ec_h0 A ec_h1 C h x p hp hx)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_922 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_760 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_427 r n I A C) ec70991_4962_1_243) (Nat.add ec70991_4962_1_463 ec70991_4962_1_413) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_772 r n I A C (ec70991_4962_1_427 r n I A C) ec70991_4962_1_243 ec70991_4962_1_463 ec70991_4962_1_413 (ec70991_4962_1_764 r n I A C ec70991_4962_1_220 (ec70991_4962_1_427 r n I A C) (ec70991_4962_1_673 r I A C) (ec70991_4962_1_827 r n I A C)) (ec70991_4962_1_765 r n I A C ec70991_4962_1_229 ec70991_4962_1_392 (nat_lit 2) (ec70991_4962_1_852 r n I A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_947 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) (Nat.add ec70991_4962_1_402 ec70991_4962_1_519) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_735 r n I A C ec70991_4962_1_402 ec70991_4962_1_519 Bool.false Bool.false (ec70991_4962_1_730 r n I A C ec70991_4962_1_367 Bool.false (nat_lit 255) (ec70991_4962_1_732 r n I A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_111 (nat_lit 0) ec70991_4962_1_355 (ec70991_4962_1_733 r n I A C) (ec70991_4962_1_723 r n I A C ec70991_4962_1_136 ec70991_4962_1_111 (ec70991_4962_1_468 I A C) (ec70991_4962_1_828 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true))) (ec70991_4962_1_866 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_949 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_4962_1_53 ec70991_4962_1_155 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) (Nat.add ec70991_4962_1_515 ec70991_4962_1_279) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_887 r n I A C (ec70991_4962_1_723 r n I A C (nat_lit 1) ec70991_4962_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42928)) (ec70991_4962_1_840 r n I A C))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_950 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) (Nat.add ec70991_4962_1_515 ec70991_4962_1_279) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_949 r n I A C ec70991_4962_1_165

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_951 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) (Nat.add ec70991_4962_1_565 ec70991_4962_1_554) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_715 r n I ec_h0 A C ec70991_4962_1_565 ec70991_4962_1_554 Bool.false Bool.false (ec70991_4962_1_710 r n I ec_h0 A C ec70991_4962_1_560 Bool.false (nat_lit 3) (ec70991_4962_1_707 r n I ec_h0 A C (ec70991_4962_1_533 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_302 r n I ec_h0) (ec70991_4962_1_405 r n I A C)) ec70991_4962_1_321 ec70991_4962_1_480 (ec70991_4962_1_695 r n I ec_h0 A C ec70991_4962_1_177 (ec70991_4962_1_533 r n I ec_h0 A C) (ec70991_4962_1_641 r n I ec_h0 A C) (ec70991_4962_1_784 r n I ec_h0 A C)) (ec70991_4962_1_716 r n I ec_h0 A C (ec70991_4962_1_302 r n I ec_h0) (ec70991_4962_1_405 r n I A C) ec70991_4962_1_339 ec70991_4962_1_216 (ec70991_4962_1_704 r n I ec_h0 A C ec70991_4962_1_185 (ec70991_4962_1_302 r n I ec_h0) (ec70991_4962_1_678 r n I ec_h0 A C) (ec70991_4962_1_705 r n I ec_h0 A C)) (ec70991_4962_1_704 r n I ec_h0 A C (nat_lit 1) (ec70991_4962_1_405 r n I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 128)) (ec70991_4962_1_820 r n I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec70991_4962_1_302 r n I ec_h0) (ec70991_4962_1_405 r n I A C)))) (ec70991_4962_1_710 r n I ec_h0 A C ec70991_4962_1_542 Bool.false (nat_lit 3) (ec70991_4962_1_707 r n I ec_h0 A C (ec70991_4962_1_302 r n I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_182 n I ec_h0) (ec70991_4962_1_118 r n)) ec70991_4962_1_336 ec70991_4962_1_447 (ec70991_4962_1_695 r n I ec_h0 A C ec70991_4962_1_185 (ec70991_4962_1_302 r n I ec_h0) (ec70991_4962_1_678 r n I ec_h0 A C) (ec70991_4962_1_705 r n I ec_h0 A C)) (ec70991_4962_1_716 r n I ec_h0 A C (ec70991_4962_1_182 n I ec_h0) (ec70991_4962_1_118 r n) ec70991_4962_1_232 ec70991_4962_1_244 (ec70991_4962_1_704 r n I ec_h0 A C ec70991_4962_1_45 (ec70991_4962_1_182 n I ec_h0) (ec70991_4962_1_442 r n I A C) (ec70991_4962_1_811 r n I ec_h0 A C)) (ec70991_4962_1_704 r n I ec_h0 A C ec70991_4962_1_64 (ec70991_4962_1_118 r n) (ec70991_4962_1_501 r n I ec_h0 A C) (ec70991_4962_1_807 r n I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec70991_4962_1_182 n I ec_h0) (ec70991_4962_1_118 r n))))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_955 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) (Nat.mul (Nat.succ (nat_lit 767)) ec70991_4962_1_589) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_730 r n I A C ec70991_4962_1_589 Bool.false (nat_lit 767) (ec70991_4962_1_950 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_958 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) (Nat.add ec70991_4962_1_557 ec70991_4962_1_571) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_4962_1_735 r n I A C ec70991_4962_1_557 ec70991_4962_1_571 Bool.false Bool.false (ec70991_4962_1_730 r n I A C ec70991_4962_1_550 Bool.false (nat_lit 2) (ec70991_4962_1_734 r n I A C ec70991_4962_1_249 ec70991_4962_1_84 ec70991_4962_1_408 ec70991_4962_1_389 (ec70991_4962_1_731 r n I A C ec70991_4962_1_229 ec70991_4962_1_393 (nat_lit 594) (ec70991_4962_1_822 r n I A C)) (ec70991_4962_1_728 r n I A C ec70991_4962_1_47 ec70991_4962_1_369 (nat_lit 256) (ec70991_4962_1_723 r n I A C ec70991_4962_1_142 ec70991_4962_1_47 (ec70991_4962_1_510 I A C) (ec70991_4962_1_823 r n I A C))) ec70991_4962_1_167)) (ec70991_4962_1_730 r n I A C ec70991_4962_1_564 Bool.false (nat_lit 767) (ec70991_4962_1_734 r n I A C ec70991_4962_1_235 (ec70991_4962_1_29 n) ec70991_4962_1_448 ec70991_4962_1_418 (ec70991_4962_1_727 r n I A C ec70991_4962_1_221 ec70991_4962_1_235 (ec70991_4962_1_664 r n I A C) (ec70991_4962_1_798 r n I A C)) (ec70991_4962_1_813 r n I A C) (ec70991_4962_1_788 r n I ec_h0 A ec_h1 C h)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_981 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec70991_4962_1_346 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_427 r n I A C) ec70991_4962_1_243) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add ec70991_4962_1_415 ec70991_4962_1_575) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_769 r n I A C (ec70991_4962_1_346 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_4962_1_427 r n I A C) ec70991_4962_1_243) ec70991_4962_1_415 ec70991_4962_1_575 (ec70991_4962_1_763 r n I A C ec70991_4962_1_149 (ec70991_4962_1_346 r I A C) ec70991_4962_1_529 (ec70991_4962_1_846 r n I A C)) (ec70991_4962_1_922 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_985 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) (Nat.add ec70991_4962_1_345 ec70991_4962_1_615) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_735 r n I A C ec70991_4962_1_345 ec70991_4962_1_615 Bool.true Bool.false (ec70991_4962_1_730 r n I A C ec70991_4962_1_315 Bool.true (nat_lit 2037) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_4962_1_725 r n I A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_4962_1_74 (nat_lit 0) ec70991_4962_1_298 (ec70991_4962_1_733 r n I A C) (ec70991_4962_1_723 r n I A C ec70991_4962_1_14 ec70991_4962_1_74 ec70991_4962_1_115 (ec70991_4962_1_836 r n I A C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec70991_4962_1_947 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_997 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) (Nat.add ec70991_4962_1_531 ec70991_4962_1_593) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_735 r n I A C ec70991_4962_1_531 ec70991_4962_1_593 Bool.false Bool.false (ec70991_4962_1_730 r n I A C ec70991_4962_1_522 Bool.false (nat_lit 767) (ec70991_4962_1_732 r n I A C ec70991_4962_1_53 ec70991_4962_1_235 ec70991_4962_1_277 ec70991_4962_1_446 (ec70991_4962_1_727 r n I A C (nat_lit 1) ec70991_4962_1_53 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42928)) (ec70991_4962_1_840 r n I A C)) (ec70991_4962_1_723 r n I A C ec70991_4962_1_221 ec70991_4962_1_235 (ec70991_4962_1_664 r n I A C) (ec70991_4962_1_798 r n I A C)) ec70991_4962_1_270)) (ec70991_4962_1_955 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1059 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_700 r n I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_715 r n I ec_h0 A C

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1060 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 128) ec70991_4962_1_200 (ec70991_4962_1_692 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_200 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_695 r n I ec_h0 A C

variable [DecidableEq I]

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_82 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (y : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) y → @LE.le.{0} Real Real.instLE y (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_50 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_50 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec70991_5798_1_50 I ec_h0)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_116 :
    @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_144 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C) ec70991_5798_1_48)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_5798_1_48 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_68 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_5798_1_83 I A C ec70991_5798_1_48 (@Eq.refl.{1} Bool Bool.true)).2.2.1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_159 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_5798_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec70991_5798_1_52 r (ec70991_5798_1_91 r n I ec_h0 A ec_h1 C h) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_204 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_186 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_186 I A C) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_5798_1_186 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_5798_1_186 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_186 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_186 I A C) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_186 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_186 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_186 I A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_186 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_186 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_186 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))))))))))))) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec70991_5798_1_186 I A C) r

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_207 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_184 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_184 I A C) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_5798_1_184 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_5798_1_184 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_184 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_184 I A C) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_184 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_184 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_184 I A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_184 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_184 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_184 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))))))))))))) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec70991_5798_1_184 I A C) r

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_210 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_186 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_186 I A C) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_186 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_186 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r)) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_186 I A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_186 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) r → @LE.le.{0} Real Real.instLE r (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_186 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_186 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r))))))))) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_5798_1_204 r I A C).2.2.2.2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_251 :
    Nat :=
  ec70991_5798_1_214 ec70991_5798_1_58

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_252 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_5798_1_237

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_263 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_224 r I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LT.lt.{0} Real Real.instLT (ec70991_5798_1_224 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_224 r I A C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec70991_5798_1_224 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_224 r I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_224 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_224 r I A C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_224 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_224 r I A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_224 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_50 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_224 r I A C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_50 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_224 r I A C)))))))))))))) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_82 I ec_h0 (ec70991_5798_1_224 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_291 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_5798_1_279

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_359 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_183 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_185 I A C)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec70991_5798_1_183 I A C) (ec70991_5798_1_185 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec70991_5798_1_32 I A C) ec70991_5798_1_48)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_464 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_438 r I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_438 r I ec_h0 A C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_438 r I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_438 r I ec_h0 A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_438 r I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_50 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_438 r I ec_h0 A C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_50 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_438 r I ec_h0 A C))))))))) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_5798_1_82 I ec_h0 (ec70991_5798_1_438 r I ec_h0 A C)).2.2.2.2.2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_467 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_438 r I ec_h0 A C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_438 r I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_438 r I ec_h0 A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_438 r I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_50 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_438 r I ec_h0 A C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_50 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_438 r I ec_h0 A C)))))))) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_5798_1_464 r I ec_h0 A C).2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_509 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_183 I A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_472 r I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_183 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_472 r I ec_h0 A C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_183 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_472 r I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_183 I A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_183 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_472 r I ec_h0 A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_472 r I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_183 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_472 r I ec_h0 A C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_183 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_472 r I ec_h0 A C))))))))) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)).2.2.2.2.2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_696 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (ec70991_5798_1_86 I A C) ec70991_5798_1_386 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 (ec70991_5798_1_86 I A C)) (Nat.mul n_1 ec70991_5798_1_386) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_688 r n I ec_h0 A C (ec70991_5798_1_86 I A C) ec70991_5798_1_386

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_698 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_5798_1_152 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec70991_5798_1_37 ec70991_5798_1_239 (Nat.add ec70991_5798_1_115 ec70991_5798_1_154) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_5798_1_152 (nat_lit 0) (ec70991_5798_1_56 ec70991_5798_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec70991_5798_1_274) (ec70991_5798_1_276 ec70991_5798_1_15 ec70991_5798_1_152 ec70991_5798_1_104 ec70991_5798_1_275) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec70991_5798_1_274 ec70991_5798_1_115 ec70991_5798_1_154 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec70991_5798_1_274 ec70991_5798_1_88 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec70991_5798_1_274 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_5798_1_52 (nat_lit 0) ec70991_5798_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec70991_5798_1_274) (ec70991_5798_1_277 (nat_lit 1) ec70991_5798_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70991_5798_1_483) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec70991_5798_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70991_5798_1_52) ec70991_5798_1_152 ec70991_5798_1_93 ec70991_5798_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec70991_5798_1_274 ec70991_5798_1_52 ec70991_5798_1_73 (nat_lit 10) (ec70991_5798_1_276 (nat_lit 1) ec70991_5798_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec70991_5798_1_483)) (ec70991_5798_1_277 ec70991_5798_1_15 ec70991_5798_1_152 ec70991_5798_1_104 ec70991_5798_1_275) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70991_5798_1_152 ec70991_5798_1_52 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_699 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_5798_1_152 n ec70991_5798_1_698 (ec70991_5798_1_95 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_700 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_5798_1_152) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec70991_5798_1_152 n (ec70991_5798_1_95 r n I ec_h0 A ec_h1 C h) ec70991_5798_1_698

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_701 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_5798_1_68 I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero n (ec70991_5798_1_68 I A C) (ec70991_5798_1_699 r n I ec_h0 A ec_h1 C h) (ec70991_5798_1_94 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_702 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_68 I A C)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true n (ec70991_5798_1_68 I A C) (ec70991_5798_1_94 r n I ec_h0 A ec_h1 C h) (ec70991_5798_1_699 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_704 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_5798_1_204 r I A C).1 ((ec70991_5798_1_141 I A C).1 (ec70991_5798_1_701 r n I ec_h0 A ec_h1 C h)) (ec70991_5798_1_146 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_705 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_184 I A C) r) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_5798_1_207 r I A C).1 ((ec70991_5798_1_142 I A C).1 (ec70991_5798_1_701 r n I ec_h0 A ec_h1 C h)) (ec70991_5798_1_146 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_709 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_186 I A C) r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_186 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true r)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ (ec70991_5798_1_210 r I A C).2.2.2.2.2.2.1 (ec70991_5798_1_704 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_744 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (ec70991_5798_1_86 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 ec70991_5798_1_212) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_212 (ec70991_5798_1_86 I A C) (ec70991_5798_1_643 r n I ec_h0 A C) (ec70991_5798_1_737 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_745 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_86 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 ec70991_5798_1_212) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_212 (ec70991_5798_1_86 I A C) (ec70991_5798_1_643 r n I ec_h0 A C) (ec70991_5798_1_737 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_752 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 63)) ec70991_5798_1_241) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_626 r n I ec_h0 A C ec70991_5798_1_241 Bool.false (nat_lit 63) (ec70991_5798_1_627 r n I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_5798_1_80 (nat_lit 0) ec70991_5798_1_230 (ec70991_5798_1_628 r n I ec_h0 A C) (ec70991_5798_1_622 r n I ec_h0 A C ec70991_5798_1_4 ec70991_5798_1_80 ec70991_5798_1_103 (ec70991_5798_1_739 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_756 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_195 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_245 ec70991_5798_1_192) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_661 r n I ec_h0 A C ec70991_5798_1_192 (ec70991_5798_1_195 I A C) (ec70991_5798_1_620 r n I ec_h0 A C) (ec70991_5798_1_741 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_760 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec70991_5798_1_86 I A C)) (Nat.mul (nat_lit 4) ec70991_5798_1_386) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_696 r n I ec_h0 A C (nat_lit 4) (ec70991_5798_1_744 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_761 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec70991_5798_1_86 I A C))) (Nat.mul (nat_lit 10) ec70991_5798_1_381) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_686 r n I ec_h0 A C (ec70991_5798_1_86 I A C) ec70991_5798_1_381 (nat_lit 10) (ec70991_5798_1_745 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_762 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70991_5798_1_86 I A C)) (Nat.mul (nat_lit 3) ec70991_5798_1_386) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_696 r n I ec_h0 A C (nat_lit 3) (ec70991_5798_1_744 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_768 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (ec70991_5798_1_196 I A C) ec70991_5798_1_404 → @Eq.{1} Real (ec70991_5798_1_195 I A C) (ec70991_5798_1_196 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_366 ec70991_5798_1_404) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_673 r n I ec_h0 A C (ec70991_5798_1_195 I A C) (ec70991_5798_1_196 I A C) ec70991_5798_1_366 ec70991_5798_1_404 (ec70991_5798_1_756 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_771 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_273 ec70991_5798_1_326) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_759 r n I ec_h0 A C (ec70991_5798_1_702 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_773 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (ec70991_5798_1_200 I A C) ec70991_5798_1_324 → @Eq.{1} Real (ec70991_5798_1_200 I A C) (ec70991_5798_1_106 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_392 ec70991_5798_1_324) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_690 r n I ec_h0 A C (ec70991_5798_1_106 I A C) (ec70991_5798_1_200 I A C) ec70991_5798_1_392 ec70991_5798_1_324 (ec70991_5798_1_761 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_777 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_435) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_626 r n I ec_h0 A C ec70991_5798_1_435 Bool.false (nat_lit 255) (ec70991_5798_1_771 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_778 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_196 I A C) (ec70991_5798_1_100 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_402 ec70991_5798_1_382) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_673 r n I ec_h0 A C (ec70991_5798_1_196 I A C) (ec70991_5798_1_100 I A C) ec70991_5798_1_402 ec70991_5798_1_382 (ec70991_5798_1_661 r n I ec_h0 A C ec70991_5798_1_238 (ec70991_5798_1_196 I A C) (ec70991_5798_1_654 r n I ec_h0 A C) (ec70991_5798_1_664 r n I ec_h0 A C)) (ec70991_5798_1_675 r n I ec_h0 A C (ec70991_5798_1_86 I A C) ec70991_5798_1_379 (nat_lit 3) (ec70991_5798_1_734 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_779 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_402 ec70991_5798_1_382) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_778 r n I ec_h0 A C (ec70991_5798_1_144 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_782 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_195 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 ec70991_5798_1_188) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_188 (ec70991_5798_1_195 I A C) (ec70991_5798_1_634 r n I ec_h0 A C) (ec70991_5798_1_765 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_784 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) ec70991_5798_1_407 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_437 ec70991_5798_1_407) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_631 r n I ec_h0 A C ec70991_5798_1_437 ec70991_5798_1_407 Bool.false Bool.true (ec70991_5798_1_777 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_786 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_245 ec70991_5798_1_166) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_661 r n I ec_h0 A C ec70991_5798_1_166 ec70991_5798_1_23 (ec70991_5798_1_576 r n I A C) (ec70991_5798_1_775 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_790 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_520) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_520 Bool.false (nat_lit 255) (ec70991_5798_1_779 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_799 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_244 ec70991_5798_1_329) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_798 r n I ec_h0 A C ec70991_5798_1_116

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_800 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (ec70991_5798_1_196 I A C) ec70991_5798_1_405 → @Eq.{1} Real (ec70991_5798_1_195 I A C) (ec70991_5798_1_196 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_371 ec70991_5798_1_405) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_687 r n I ec_h0 A C (ec70991_5798_1_195 I A C) (ec70991_5798_1_196 I A C) ec70991_5798_1_371 ec70991_5798_1_405 (ec70991_5798_1_782 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_808 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_245 ec70991_5798_1_155) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_661 r n I ec_h0 A C ec70991_5798_1_155 ec70991_5798_1_27 (ec70991_5798_1_572 r n I A C) (ec70991_5798_1_787 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_809 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) ec70991_5798_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245 ec70991_5798_1_155) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_659 r n I ec_h0 A C ec70991_5798_1_155 ec70991_5798_1_27 (ec70991_5798_1_572 r n I A C) (ec70991_5798_1_787 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_813 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_195 I A C) (ec70991_5798_1_196 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_366 ec70991_5798_1_404) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_768 r n I ec_h0 A C (ec70991_5798_1_659 r n I ec_h0 A C ec70991_5798_1_238 (ec70991_5798_1_196 I A C) (ec70991_5798_1_654 r n I ec_h0 A C) (ec70991_5798_1_664 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_814 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_366 ec70991_5798_1_404) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_813 r n I ec_h0 A C (ec70991_5798_1_359 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_818 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_197 I A C) (ec70991_5798_1_101 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_410 ec70991_5798_1_393) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_687 r n I ec_h0 A C (ec70991_5798_1_197 I A C) (ec70991_5798_1_101 I A C) ec70991_5798_1_410 ec70991_5798_1_393 (ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_248 (ec70991_5798_1_197 I A C) (ec70991_5798_1_656 r n I ec_h0 A C) (ec70991_5798_1_683 r n I ec_h0 A C)) (ec70991_5798_1_760 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_819 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_410 ec70991_5798_1_393) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_818 r n I ec_h0 A C (ec70991_5798_1_143 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_822 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70991_5798_1_27)) (Nat.mul (nat_lit 1) ec70991_5798_1_352) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_671 r n I ec_h0 A C ec70991_5798_1_27 ec70991_5798_1_352 (nat_lit 1) (ec70991_5798_1_808 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_827 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 ec70991_5798_1_164) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_164 ec70991_5798_1_23 (ec70991_5798_1_586 r n I ec_h0 A C) (ec70991_5798_1_804 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_830 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_508) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_508 Bool.false (nat_lit 255) (ec70991_5798_1_814 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_832 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_5798_1_527) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_691 r n I ec_h0 A C ec70991_5798_1_527 Bool.false (nat_lit 127) (ec70991_5798_1_819 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_834 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_23) ec70991_5798_1_357 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_5798_1_55 ec70991_5798_1_23)) (Nat.add ec70991_5798_1_356 ec70991_5798_1_357) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_670 r n I ec_h0 A C ec70991_5798_1_55 ec70991_5798_1_23 ec70991_5798_1_356 ec70991_5798_1_357 (ec70991_5798_1_822 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_835 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) ec70991_5798_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245 ec70991_5798_1_128) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_659 r n I ec_h0 A C ec70991_5798_1_128 ec70991_5798_1_26 (ec70991_5798_1_548 r n I A C) (ec70991_5798_1_825 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_842 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_514 ec70991_5798_1_523) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_514 ec70991_5798_1_523 Bool.false Bool.false (ec70991_5798_1_830 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_844 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 ec70991_5798_1_158) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_158 ec70991_5798_1_27 (ec70991_5798_1_577 r n I ec_h0 A C) (ec70991_5798_1_829 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_845 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) ec70991_5798_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 ec70991_5798_1_158) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_158 ec70991_5798_1_27 (ec70991_5798_1_577 r n I ec_h0 A C) (ec70991_5798_1_829 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_852 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70991_5798_1_27)) (Nat.mul (nat_lit 1) ec70991_5798_1_354) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_686 r n I ec_h0 A C ec70991_5798_1_27 ec70991_5798_1_354 (nat_lit 1) (ec70991_5798_1_844 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_855 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 ec70991_5798_1_140) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_140 ec70991_5798_1_26 (ec70991_5798_1_574 r n I ec_h0 A C) (ec70991_5798_1_843 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_856 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) ec70991_5798_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 ec70991_5798_1_140) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_140 ec70991_5798_1_26 (ec70991_5798_1_574 r n I ec_h0 A C) (ec70991_5798_1_843 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_859 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_196 I A C) (ec70991_5798_1_100 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_403 ec70991_5798_1_396) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_687 r n I ec_h0 A C (ec70991_5798_1_196 I A C) (ec70991_5798_1_100 I A C) ec70991_5798_1_403 ec70991_5798_1_396 (ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_231 (ec70991_5798_1_196 I A C) (ec70991_5798_1_648 r n I ec_h0 A C) (ec70991_5798_1_725 r n I ec_h0 A C)) (ec70991_5798_1_762 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_860 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_403 ec70991_5798_1_396) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_859 r n I ec_h0 A C (ec70991_5798_1_144 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_866 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_23) ec70991_5798_1_364 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_5798_1_55 ec70991_5798_1_23)) (Nat.add ec70991_5798_1_360 ec70991_5798_1_364) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_689 r n I ec_h0 A C ec70991_5798_1_55 ec70991_5798_1_23 ec70991_5798_1_360 ec70991_5798_1_364 (ec70991_5798_1_852 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_867 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_163 ec70991_5798_1_318 → @Eq.{1} Real ec70991_5798_1_163 ec70991_5798_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_349 ec70991_5798_1_318) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_690 r n I ec_h0 A C ec70991_5798_1_26 ec70991_5798_1_163 ec70991_5798_1_349 ec70991_5798_1_318 (ec70991_5798_1_855 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_872 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_5798_1_521) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_691 r n I ec_h0 A C ec70991_5798_1_521 Bool.false (nat_lit 127) (ec70991_5798_1_860 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_874 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) ec70991_5798_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245 ec70991_5798_1_96) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_659 r n I ec_h0 A C ec70991_5798_1_96 ec70991_5798_1_163 (ec70991_5798_1_436 r I A C) (ec70991_5798_1_864 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_880 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_195 I A C) (ec70991_5798_1_196 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_371 ec70991_5798_1_405) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_800 r n I ec_h0 A C (ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_231 (ec70991_5798_1_196 I A C) (ec70991_5798_1_648 r n I ec_h0 A C) (ec70991_5798_1_725 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_881 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_371 ec70991_5798_1_405) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_880 r n I ec_h0 A C (ec70991_5798_1_359 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_882 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_530 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_526 ec70991_5798_1_530) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_693 r n I ec_h0 A C ec70991_5798_1_526 ec70991_5798_1_530 Bool.false Bool.false (ec70991_5798_1_872 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_888 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_242 ec70991_5798_1_254) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_763 r n I ec_h0 A C (ec70991_5798_1_752 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_892 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (ec70991_5798_1_200 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 ec70991_5798_1_108) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_108 (ec70991_5798_1_200 I A C) (ec70991_5798_1_539 r I ec_h0 A C) (ec70991_5798_1_877 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_894 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_5798_1_512) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_691 r n I ec_h0 A C ec70991_5798_1_512 Bool.false (nat_lit 127) (ec70991_5798_1_881 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_905 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) ec70991_5798_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 ec70991_5798_1_87) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_87 ec70991_5798_1_163 (ec70991_5798_1_506 r I ec_h0 A C) (ec70991_5798_1_893 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_912 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_27 ec70991_5798_1_353 → @Eq.{1} Real ec70991_5798_1_27 ec70991_5798_1_162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_281 ec70991_5798_1_353) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_669 r n I ec_h0 A C ec70991_5798_1_162 ec70991_5798_1_27 ec70991_5798_1_281 ec70991_5798_1_353 (ec70991_5798_1_899 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_923 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_5798_1_269) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_922 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_934 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_282) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_282 Bool.false (nat_lit 255) (ec70991_5798_1_923 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_936 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_2 ec70991_5798_1_99 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_2 ec70991_5798_1_162 ec70991_5798_1_99 (ec70991_5798_1_928 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_942 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) ec70991_5798_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 (nat_lit 1)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C (nat_lit 1) ec70991_5798_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21648)) (ec70991_5798_1_936 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_943 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 (nat_lit 1)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C (nat_lit 1) ec70991_5798_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21648)) (ec70991_5798_1_936 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_946 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_27 ec70991_5798_1_358 → @Eq.{1} Real ec70991_5798_1_27 ec70991_5798_1_162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_278 ec70991_5798_1_358) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_690 r n I ec_h0 A C ec70991_5798_1_162 ec70991_5798_1_27 ec70991_5798_1_278 ec70991_5798_1_358 (ec70991_5798_1_937 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_947 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_327 ec70991_5798_1_379) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_940 r n I ec_h0 A C (ec70991_5798_1_702 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_949 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_162 ec70991_5798_1_283 → @Eq.{1} Real ec70991_5798_1_162 ec70991_5798_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_265 ec70991_5798_1_283) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_690 r n I ec_h0 A C ec70991_5798_1_52 ec70991_5798_1_162 ec70991_5798_1_265 ec70991_5798_1_283 (ec70991_5798_1_943 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_954 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 1791)) ec70991_5798_1_486) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_486 Bool.false (nat_lit 1791) (ec70991_5798_1_947 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_956 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_425 ec70991_5798_1_429) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_817 r n I ec_h0 A C (ec70991_5798_1_799 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_957 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_5798_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_5798_1_264) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_684 r n I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_5798_1_52 (nat_lit 0) ec70991_5798_1_264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_5798_1_680 r n I ec_h0 A C)) (ec70991_5798_1_942 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_958 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_5798_1_264) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_957 r n I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_960 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_5798_1_55 ec70991_5798_1_23)) (Nat.add ec70991_5798_1_356 ec70991_5798_1_357) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_834 r n I ec_h0 A C (ec70991_5798_1_786 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_963 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 465)) ec70991_5798_1_284) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_691 r n I ec_h0 A C ec70991_5798_1_284 Bool.true (nat_lit 465) (ec70991_5798_1_958 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_966 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_514 ec70991_5798_1_523) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_842 r n I ec_h0 A C (ec70991_5798_1_790 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_967 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_26 ec70991_5798_1_335 → @Eq.{1} Real ec70991_5798_1_26 ec70991_5798_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_487 ec70991_5798_1_335) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_669 r n I ec_h0 A C ec70991_5798_1_111 ec70991_5798_1_26 ec70991_5798_1_487 ec70991_5798_1_335 (ec70991_5798_1_960 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_968 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_428 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_301 ec70991_5798_1_428) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_693 r n I ec_h0 A C ec70991_5798_1_301 ec70991_5798_1_428 Bool.true Bool.false (ec70991_5798_1_963 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_972 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_600 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_585 ec70991_5798_1_600) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_585 ec70991_5798_1_600 Bool.false Bool.false (ec70991_5798_1_966 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_978 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_200 I A C) (ec70991_5798_1_106 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_392 ec70991_5798_1_324) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_773 r n I ec_h0 A C (ec70991_5798_1_892 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_979 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_392 ec70991_5798_1_324) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_978 r n I ec_h0 A C (ec70991_5798_1_145 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_981 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_437 ec70991_5798_1_407) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_784 r n I ec_h0 A ec_h1 C h (ec70991_5798_1_888 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_983 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_5798_1_55 ec70991_5798_1_23)) (Nat.add ec70991_5798_1_360 ec70991_5798_1_364) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_866 r n I ec_h0 A C (ec70991_5798_1_827 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_984 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_5798_1_494) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_691 r n I ec_h0 A C ec70991_5798_1_494 Bool.false (nat_lit 127) (ec70991_5798_1_979 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_986 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) ec70991_5798_1_579 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_542 ec70991_5798_1_579) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_631 r n I ec_h0 A C ec70991_5798_1_542 ec70991_5798_1_579 Bool.true Bool.false (ec70991_5798_1_981 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_988 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_26 ec70991_5798_1_348 → @Eq.{1} Real ec70991_5798_1_26 ec70991_5798_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_492 ec70991_5798_1_348) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_690 r n I ec_h0 A C ec70991_5798_1_111 ec70991_5798_1_26 ec70991_5798_1_492 ec70991_5798_1_348 (ec70991_5798_1_983 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_989 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_517 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_498 ec70991_5798_1_517) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_693 r n I ec_h0 A C ec70991_5798_1_498 ec70991_5798_1_517 Bool.false Bool.false (ec70991_5798_1_984 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_991 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_526 ec70991_5798_1_530) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_882 r n I ec_h0 A C (ec70991_5798_1_832 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_992 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_5798_1_27 ec70991_5798_1_162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_281 ec70991_5798_1_353) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_912 r n I ec_h0 A C (ec70991_5798_1_809 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_993 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_281 ec70991_5798_1_353) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_992 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_994 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_5798_1_163 ec70991_5798_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_339 ec70991_5798_1_306) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_848 r n I ec_h0 A C (ec70991_5798_1_874 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_995 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_339 ec70991_5798_1_306) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_994 r n I ec_h0 A C ec70991_5798_1_198

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1000 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_298 ec70991_5798_1_365) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_999 r n I ec_h0 A C ec70991_5798_1_116

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1001 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 1279)) ec70991_5798_1_449) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_449 Bool.false (nat_lit 1279) (ec70991_5798_1_993 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1002 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_602 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_588 ec70991_5798_1_602) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_693 r n I ec_h0 A C ec70991_5798_1_588 ec70991_5798_1_602 Bool.false Bool.false (ec70991_5798_1_991 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1003 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 1279)) ec70991_5798_1_450) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_450 Bool.false (nat_lit 1279) (ec70991_5798_1_995 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1005 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 4)) ec70991_5798_1_460) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_460 Bool.false (nat_lit 4) (ec70991_5798_1_1000 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1007 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_267 ec70991_5798_1_345) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_1006 r n I ec_h0 A C (ec70991_5798_1_159 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1009 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_314 ec70991_5798_1_323) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_1004 r n I ec_h0 A C (ec70991_5798_1_700 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1010 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_583 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_456 ec70991_5798_1_583) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_456 ec70991_5798_1_583 Bool.false Bool.false (ec70991_5798_1_1003 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1012 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_451 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_470 ec70991_5798_1_451) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_470 ec70991_5798_1_451 Bool.false Bool.false (ec70991_5798_1_1005 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1013 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_439) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_439 Bool.false (nat_lit 255) (ec70991_5798_1_1007 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1015 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 1279)) ec70991_5798_1_447) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_447 Bool.false (nat_lit 1279) (ec70991_5798_1_1009 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1017 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_490 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_448 ec70991_5798_1_490) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_448 ec70991_5798_1_490 Bool.false Bool.false (ec70991_5798_1_1013 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1018 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_5798_1_163 ec70991_5798_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_349 ec70991_5798_1_318) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_867 r n I ec_h0 A C (ec70991_5798_1_905 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1019 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_349 ec70991_5798_1_318) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1018 r n I ec_h0 A C ec70991_5798_1_198

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1021 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_463) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_691 r n I ec_h0 A C ec70991_5798_1_463 Bool.false (nat_lit 255) (ec70991_5798_1_1019 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1023 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_5798_1_27 ec70991_5798_1_162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_278 ec70991_5798_1_358) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_946 r n I ec_h0 A C (ec70991_5798_1_845 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1024 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_278 ec70991_5798_1_358) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1023 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1026 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_587 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_473 ec70991_5798_1_587) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_693 r n I ec_h0 A C ec70991_5798_1_473 ec70991_5798_1_587 Bool.false Bool.false (ec70991_5798_1_1021 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1028 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_296 ec70991_5798_1_369) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1027 r n I ec_h0 A C ec70991_5798_1_116

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1029 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_453) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_691 r n I ec_h0 A C ec70991_5798_1_453 Bool.false (nat_lit 255) (ec70991_5798_1_1024 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1030 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_320 ec70991_5798_1_336) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_1025 r n I ec_h0 A C (ec70991_5798_1_700 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1031 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_458 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_469 ec70991_5798_1_458) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_693 r n I ec_h0 A C ec70991_5798_1_469 ec70991_5798_1_458 Bool.false Bool.false (ec70991_5798_1_1028 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1032 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_452) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_691 r n I ec_h0 A C ec70991_5798_1_452 Bool.false (nat_lit 255) (ec70991_5798_1_1030 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1075 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_522 ec70991_5798_1_545) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_858 r n I ec_h0 A C (ec70991_5798_1_956 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1076 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_5798_1_26 ec70991_5798_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_487 ec70991_5798_1_335) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_967 r n I ec_h0 A C (ec70991_5798_1_835 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1077 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_487 ec70991_5798_1_335) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1076 r n I ec_h0 A C ec70991_5798_1_114

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1080 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) ec70991_5798_1_633 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_594 ec70991_5798_1_633) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_631 r n I ec_h0 A C ec70991_5798_1_594 ec70991_5798_1_633 Bool.false Bool.false (ec70991_5798_1_1075 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1081 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 1279)) ec70991_5798_1_543) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_543 Bool.false (nat_lit 1279) (ec70991_5798_1_1077 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1083 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_455 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_546 ec70991_5798_1_455) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_546 ec70991_5798_1_455 Bool.false Bool.false (ec70991_5798_1_1081 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1085 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_287 ec70991_5798_1_303) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_948 r n I ec_h0 A C (ec70991_5798_1_934 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1086 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_5798_1_162 ec70991_5798_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_265 ec70991_5798_1_283) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_949 r n I ec_h0 A C (ec70991_5798_1_935 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1087 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_5798_1_26 ec70991_5798_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_492 ec70991_5798_1_348) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_988 r n I ec_h0 A C (ec70991_5798_1_856 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1088 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_492 ec70991_5798_1_348) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1087 r n I ec_h0 A C ec70991_5798_1_114

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1089 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_265 ec70991_5798_1_283) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1086 r n I ec_h0 A C ec70991_5798_1_225

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1090 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_562 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_434 ec70991_5798_1_562) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_434 ec70991_5798_1_562 Bool.true Bool.false (ec70991_5798_1_1085 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1091 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 465)) ec70991_5798_1_422) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_691 r n I ec_h0 A C ec70991_5798_1_422 Bool.false (nat_lit 465) (ec70991_5798_1_1089 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1093 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_547) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_691 r n I ec_h0 A C ec70991_5798_1_547 Bool.false (nat_lit 255) (ec70991_5798_1_1088 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1094 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_459 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_549 ec70991_5798_1_459) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_693 r n I ec_h0 A C ec70991_5798_1_549 ec70991_5798_1_459 Bool.false Bool.false (ec70991_5798_1_1093 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1095 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_479 r I ec_h0 A C)) (ec70991_5798_1_261 ec70991_5798_1_205) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 21648) ec70991_5798_1_259 (Nat.add (Nat.add ec70991_5798_1_697 ec70991_5798_1_711) (Nat.mul (Nat.succ n_1) (Nat.add (ec70991_5798_1_261 ec70991_5798_1_205) (Nat.add ec70991_5798_1_295 ec70991_5798_1_300))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (Nat.add ec70991_5798_1_697 ec70991_5798_1_711) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_5798_1_394 r I ec_h0 A C) (ec70991_5798_1_479 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) (Nat.add ec70991_5798_1_697 ec70991_5798_1_711) (ec70991_5798_1_394 r I ec_h0 A C) (ec70991_5798_1_479 r I ec_h0 A C) (Nat.add ec70991_5798_1_295 ec70991_5798_1_300) (ec70991_5798_1_261 ec70991_5798_1_205) (ec70991_5798_1_1084 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1097 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_498 ec70991_5798_1_517) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_989 r n I ec_h0 A C (ec70991_5798_1_894 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1099 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_457 ec70991_5798_1_297) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_1096 r n I ec_h0 A C (ec70991_5798_1_709 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1102 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_529) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_529 Bool.false (nat_lit 255) (ec70991_5798_1_1099 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1107 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_597 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_531 ec70991_5798_1_597) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_531 ec70991_5798_1_597 Bool.false Bool.false (ec70991_5798_1_1102 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1109 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 21648) ec70991_5798_1_259 (Nat.add (Nat.add ec70991_5798_1_697 ec70991_5798_1_711) (Nat.mul (Nat.succ n_1) (Nat.add (ec70991_5798_1_261 ec70991_5798_1_205) (Nat.add ec70991_5798_1_295 ec70991_5798_1_300))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (Nat.add ec70991_5798_1_697 ec70991_5798_1_711) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_5798_1_394 r I ec_h0 A C) (ec70991_5798_1_479 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1095 r n I ec_h0 A C (ec70991_5798_1_766 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1110 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 21648) ec70991_5798_1_259 (Nat.add (Nat.add ec70991_5798_1_697 ec70991_5798_1_711) (Nat.mul (Nat.succ (nat_lit 127)) (Nat.add (ec70991_5798_1_261 ec70991_5798_1_205) (Nat.add ec70991_5798_1_295 ec70991_5798_1_300))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (Nat.add ec70991_5798_1_697 ec70991_5798_1_711) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_5798_1_394 r I ec_h0 A C) (ec70991_5798_1_479 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1109 r n I ec_h0 A C (nat_lit 127)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1111 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (Nat.add ec70991_5798_1_697 ec70991_5798_1_711) Bool.true → @LT.lt.{0} Real Real.instLT (ec70991_5798_1_394 r I ec_h0 A C) (ec70991_5798_1_479 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1110 r n I ec_h0 A C (@Eq.refl.{1} Bool Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1112 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_462 ec70991_5798_1_309) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_1108 r n I ec_h0 A C (ec70991_5798_1_709 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1113 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 127)) ec70991_5798_1_532) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_691 r n I ec_h0 A C ec70991_5798_1_532 Bool.false (nat_lit 127) (ec70991_5798_1_1112 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1114 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_448 ec70991_5798_1_490) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_1017 r n I ec_h0 A ec_h1 C h (ec70991_5798_1_954 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1115 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_542 ec70991_5798_1_579) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_986 r n I ec_h0 A ec_h1 C h (ec70991_5798_1_1014 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1116 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) ec70991_5798_1_651 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_619 ec70991_5798_1_651) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_631 r n I ec_h0 A C ec70991_5798_1_619 ec70991_5798_1_651 Bool.true Bool.false (ec70991_5798_1_1115 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1118 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_470 ec70991_5798_1_451) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_1012 r n I ec_h0 A C (ec70991_5798_1_1015 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1119 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_571 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_566 ec70991_5798_1_571) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_566 ec70991_5798_1_571 Bool.false Bool.false (ec70991_5798_1_1118 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1120 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_301 ec70991_5798_1_428) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_968 r n I ec_h0 A C (ec70991_5798_1_1091 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1121 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_578 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_507 ec70991_5798_1_578) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_693 r n I ec_h0 A C ec70991_5798_1_507 ec70991_5798_1_578 Bool.true Bool.false (ec70991_5798_1_1120 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1122 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_546 ec70991_5798_1_455) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1083 r n I ec_h0 A C (ec70991_5798_1_1001 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1123 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_469 ec70991_5798_1_458) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_1031 r n I ec_h0 A C (ec70991_5798_1_1032 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1124 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_596 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_567 ec70991_5798_1_596) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_693 r n I ec_h0 A C ec70991_5798_1_567 ec70991_5798_1_596 Bool.false Bool.false (ec70991_5798_1_1123 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1125 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_549 ec70991_5798_1_459) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1094 r n I ec_h0 A C (ec70991_5798_1_1029 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1126 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_456 ec70991_5798_1_583) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1010 r n I ec_h0 A C (ec70991_5798_1_1122 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1127 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_434 ec70991_5798_1_562) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1090 r n I ec_h0 A C (ec70991_5798_1_1117 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1128 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_642 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_589 ec70991_5798_1_642) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_589 ec70991_5798_1_642 Bool.true Bool.false (ec70991_5798_1_1127 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1129 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_507 ec70991_5798_1_578) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1121 r n I ec_h0 A C (ec70991_5798_1_1097 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1130 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_473 ec70991_5798_1_587) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1026 r n I ec_h0 A C (ec70991_5798_1_1125 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1131 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_645 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_603 ec70991_5798_1_645) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_693 r n I ec_h0 A C ec70991_5798_1_603 ec70991_5798_1_645 Bool.true Bool.false (ec70991_5798_1_1129 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1132 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_566 ec70991_5798_1_571) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_1119 r n I ec_h0 A ec_h1 C h (ec70991_5798_1_1114 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1133 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_650 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_618 ec70991_5798_1_650) (Bool.or Bool.false Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_618 ec70991_5798_1_650 Bool.false Bool.true (ec70991_5798_1_1132 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1134 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_585 ec70991_5798_1_600) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_972 r n I ec_h0 A C (ec70991_5798_1_1126 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1135 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_588 ec70991_5798_1_602) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1002 r n I ec_h0 A C (ec70991_5798_1_1130 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1136 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_589 ec70991_5798_1_642) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1128 r n I ec_h0 A C (ec70991_5798_1_1134 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1137 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_703 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_677 ec70991_5798_1_703) (Bool.or Bool.true Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_677 ec70991_5798_1_703 Bool.true Bool.true (ec70991_5798_1_1136 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1138 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_603 ec70991_5798_1_645) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1131 r n I ec_h0 A C (ec70991_5798_1_1135 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1139 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_711 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_697 ec70991_5798_1_711) (Bool.or Bool.true Bool.true) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_693 r n I ec_h0 A C ec70991_5798_1_697 ec70991_5798_1_711 Bool.true Bool.true (ec70991_5798_1_1138 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1146 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_183 I A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_472 r I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_183 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_472 r I ec_h0 A C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_183 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_472 r I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_183 I A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_183 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_472 r I ec_h0 A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_472 r I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_183 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_472 r I ec_h0 A C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_183 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_472 r I ec_h0 A C))))))))) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_509 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1148 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 192) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 192) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 192) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_120 d) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_609 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1149 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_294 r I ec_h0 A C) (ec70991_5798_1_294 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_302 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1151 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_438 r I ec_h0 A C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_438 r I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_438 r I ec_h0 A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_438 r I ec_h0 A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_50 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_438 r I ec_h0 A C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_438 r I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_50 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_438 r I ec_h0 A C)))))))) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_467 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1152 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_610 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_610 r I ec_h0 A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) (Nat.add k l) Bool.true :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_615 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1154 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_224 r I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LT.lt.{0} Real Real.instLT (ec70991_5798_1_224 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_224 r I A C) → @LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (ec70991_5798_1_224 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_224 r I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_224 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_224 r I A C) → @LE.le.{0} Real Real.instLE (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_224 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_50 I ec_h0) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_50 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_224 r I A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_224 r I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_50 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_224 r I A C)))) (@LT.lt.{0} Real Real.instLT (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_50 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_224 r I A C)))))))))))))) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_263 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1156 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (b : Real), (@LE.le.{0} Real Real.instLE (ec70991_5798_1_438 r I ec_h0 A C) b → False) → @LT.lt.{0} Real Real.instLT b (ec70991_5798_1_438 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_444 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1159 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (b : Real), (@LE.le.{0} Real Real.instLE (ec70991_5798_1_472 r I ec_h0 A C) b → False) → @LT.lt.{0} Real Real.instLT b (ec70991_5798_1_472 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_477 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1161 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C)) (ec70991_5798_1_294 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_120 ec70991_5798_1_89) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_712 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1162 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) (Nat.mul (Nat.succ n) k) s :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_614 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1164 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 192) ec70991_5798_1_120 (ec70991_5798_1_605 r I ec_h0 A C)) (ec70991_5798_1_472 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_120 (nat_lit 1)) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_723 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1165 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_610 r I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_616 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1166 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_610 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_610 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_612 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1167 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_693 r n I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1168 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_668 r n I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1169 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_667 r n I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1170 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_691 r n I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1171 :
    ∀ (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C)) → @LT.lt.{0} Real Real.instLT (ec70991_5798_1_1145 r I A C) (ec70991_5798_1_1147 r I ec_h0 A C) :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec70991_5798_1_1147 r I ec_h0 A C) (ec70991_5798_1_1145 r I A C) h

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1172 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C)) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_1145 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_1147 r I ec_h0 A C)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec70991_5798_1_1145 r I A C) (ec70991_5798_1_1147 r I ec_h0 A C) (ec70991_5798_1_1171 r I ec_h0 A C h_1) (ec70991_5798_1_704 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1173 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_5798_1_1147 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_5798_1_1145 r I A C) (ec70991_5798_1_1147 r I ec_h0 A C) ((ec70991_5798_1_210 r I A C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec70991_5798_1_68 I A C) ec70991_5798_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero r (ec70991_5798_1_146 r n I ec_h0 A ec_h1 C h))) (ec70991_5798_1_1171 r I ec_h0 A C h_1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1174 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C)) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_183 I A C) (ec70991_5798_1_472 r I ec_h0 A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_183 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_472 r I ec_h0 A C))) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C))) ↦ (ec70991_5798_1_1146 r I ec_h0 A C).2.2.2.2.2.1 (ec70991_5798_1_1173 r n I ec_h0 A ec_h1 C h h_1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1175 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_5798_1_472 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C))) ↦ ec70991_5798_1_1159 r I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_5798_1_1153 r I ec_h0 A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70991_5798_1_1147 r I ec_h0 A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec70991_5798_1_1146 r I ec_h0 A C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec70991_5798_1_168 I A C)).1) (ec70991_5798_1_1173 r n I ec_h0 A ec_h1 C h h_1))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1176 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_5798_1_438 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C))) ↦ ec70991_5798_1_1156 r I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_5798_1_1157 r I ec_h0 A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70991_5798_1_1153 r I ec_h0 A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec70991_5798_1_464 r I ec_h0 A C).1 (ec70991_5798_1_33 I ec_h0)) (ec70991_5798_1_1175 r n I ec_h0 A ec_h1 C h h_1))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1177 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C)) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_5798_1_1141 I ec_h0) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec70991_5798_1_1141 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_5798_1_1141 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70991_5798_1_1153 r I ec_h0 A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_5798_1_1141 I ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_5798_1_1157 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec70991_5798_1_1153 r I ec_h0 A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec70991_5798_1_1151 r I ec_h0 A C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70991_5798_1_1157 r I ec_h0 A C) (ec70991_5798_1_1176 r n I ec_h0 A ec_h1 C h h_1))) (ec70991_5798_1_1175 r n I ec_h0 A ec_h1 C h h_1))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1178 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_1141 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec70991_5798_1_1141 I ec_h0) n (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ci I ec_h0 A ec_h1 C n r h) (ec70991_5798_1_1177 r n I ec_h0 A ec_h1 C h h_1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1179 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C)) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_5798_1_50 I ec_h0) (ec70991_5798_1_224 r I A C)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec70991_5798_1_515 r I ec_h0 A C) (ec70991_5798_1_223 r I A C))) ↦ (ec70991_5798_1_1154 r I ec_h0 A C).1 (ec70991_5798_1_1177 r n I ec_h0 A ec_h1 C h h_1) (ec70991_5798_1_705 r n I ec_h0 A ec_h1 C h)

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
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

open OAI.NumberTheory.Vojta.Geometry.Boundary (logv )

lemma finite_le {a b : ℤ} (ha : a ≠ 0) (hb : b ∣ a) (v : FinPlace ℚ) :
    logv (.fin v) a ≤ logv (.fin v) b := by
  let w := Place.fin v
  refine Real.log_le_log (w.abv.pos (Int.cast_ne_zero.mpr ha)) ?_
  obtain ⟨c, rfl⟩ := hb
  rw [Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.abv.nonneg _)
    ((w.isNonarchimedean (Place.not_isInf_fin _)).apply_intCast_le_one
      )

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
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
@[reducible] noncomputable def ec70422_1298_1_736 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_629 n ec70422_1298_1_223

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_DataOps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Effective.repAddEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAddHom _root_.OAI.NumberTheory.Transcendence.Effective.repLinearMap _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computation with options, sums, natural numbers and Fin

More basics for `eff` (see Tactic.lean, Basic.lean).
-/

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

namespace Tactic


end Tactic

/-! ### Option -/

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_option_get :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((o : Option α) → @Eq Bool (@Option.isSome α o) Bool.true → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Option α) (fun (o : Option α) ↦ @Eq Bool (@Option.isSome α o) Bool.true → α) (@OAI.NumberTheory.Transcendence.Effective.repOption α inst) fun (x : Option α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@Eq Bool (@Option.isSome α x) Bool.true) (fun (a : @Eq Bool (@Option.isSome α x) Bool.true) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@Eq Bool (@Option.isSome α x) Bool.true)) fun (x : @Eq Bool (@Option.isSome α x) Bool.true) ↦ inst) (@Option.get α))) := by
  exact (@OAI.NumberTheory.Transcendence.Effective.Runs.can OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.second (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((o : Option α) → @Eq Bool (@Option.isSome α o) Bool.true → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Option α) (fun (o : Option α) ↦ @Eq Bool (@Option.isSome α o) Bool.true → α) (@OAI.NumberTheory.Transcendence.Effective.repOption α inst) fun (x : Option α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@Eq Bool (@Option.isSome α x) Bool.true) (fun (a : @Eq Bool (@Option.isSome α x) Bool.true) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@Eq Bool (@Option.isSome α x) Bool.true)) fun (x : @Eq Bool (@Option.isSome α x) Bool.true) ↦ inst) (@Option.get α)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.second (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)))) (@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.getE ((o : Option α) → @Eq Bool (@Option.isSome α o) Bool.true → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (Option α) (fun (o : Option α) ↦ @Eq Bool (@Option.isSome α o) Bool.true → α) (@OAI.NumberTheory.Transcendence.Effective.repOption α inst) fun (x : Option α) ↦ @OAI.NumberTheory.Transcendence.Effective.repFun (@Eq Bool (@Option.isSome α x) Bool.true) (fun (a : @Eq Bool (@Option.isSome α x) Bool.true) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@Eq Bool (@Option.isSome α x) Bool.true)) fun (x : @Eq Bool (@Option.isSome α x) Bool.true) ↦ inst) (@Option.get α)) fun (α : Type u) [h : OAI.NumberTheory.Transcendence.Effective.ERep α] (x : Option α) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow OAI.NumberTheory.Transcendence.Effective.envNil (OAI.NumberTheory.Transcendence.Effective.EProg.lam (OAI.NumberTheory.Transcendence.Effective.EProg.second (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here))) (@OAI.NumberTheory.Transcendence.Effective.getE (Option α) (@OAI.NumberTheory.Transcendence.Effective.repOption α h) x) (@OAI.NumberTheory.Transcendence.Effective.getE (@Eq Bool (@Option.isSome α x) Bool.true → α) (@OAI.NumberTheory.Transcendence.Effective.repFun (@Eq Bool (@Option.isSome α x) Bool.true) (fun (a : @Eq Bool (@Option.isSome α x) Bool.true) ↦ α) (OAI.NumberTheory.Transcendence.Effective.repProof (@Eq Bool (@Option.isSome α x) Bool.true)) fun (x : @Eq Bool (@Option.isSome α x) Bool.true) ↦ h) (@Option.get α x)) fun (token : OAI.NumberTheory.Transcendence.Effective.EToken) (h_1 : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Option α) (@OAI.NumberTheory.Transcendence.Effective.repOption α h) x)) (p : @Eq Bool (@Option.isSome α x) Bool.true) ↦ OAI.NumberTheory.Transcendence.Effective.solveArrow (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) (OAI.NumberTheory.Transcendence.Effective.EProg.second (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE (@Eq Bool (@Option.isSome α x) Bool.true) (OAI.NumberTheory.Transcendence.Effective.repProof (@Eq Bool (@Option.isSome α x) Bool.true)) p) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@Option.get α x p)) fun (token_1 : OAI.NumberTheory.Transcendence.Effective.EToken) (algorithm : OAI.NumberTheory.Transcendence.Effective.Runs (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (@Eq Bool (@Option.isSome α x) Bool.true) (OAI.NumberTheory.Transcendence.Effective.repProof (@Eq Bool (@Option.isSome α x) Bool.true)) p)) ↦ @OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.second (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@Option.get α x p)) (@OAI.NumberTheory.Transcendence.Effective.Runs.wrap (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.second (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here)) (@OAI.NumberTheory.Transcendence.Effective.getE α h (@Option.get α x p)) (OAI.NumberTheory.Transcendence.Effective.Tactic.secondEv (OAI.NumberTheory.Transcendence.Effective.envMore (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1) (OAI.NumberTheory.Transcendence.Effective.EProg.lift OAI.NumberTheory.Transcendence.Effective.EProg.here) (@OAI.NumberTheory.Transcendence.Effective.getE Bool OAI.NumberTheory.Transcendence.Effective.repBool (@Option.isSome α x)) (@OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Bool (@Option.isSome α x) Bool.true) fun (h_2 : @Eq Bool (@Option.isSome α x) Bool.true) ↦ @OAI.NumberTheory.Transcendence.Effective.getE α h (@Option.get α x h_2)) (OAI.NumberTheory.Transcendence.Effective.Tactic.liftEv (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) token_1 OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Option α) (@OAI.NumberTheory.Transcendence.Effective.repOption α h) x) (@OAI.NumberTheory.Transcendence.Effective.Runs.unwrap (OAI.NumberTheory.Transcendence.Effective.envMore OAI.NumberTheory.Transcendence.Effective.envNil token) OAI.NumberTheory.Transcendence.Effective.EProg.here (@OAI.NumberTheory.Transcendence.Effective.getE (Option α) (@OAI.NumberTheory.Transcendence.Effective.repOption α h) x) h_1)) p))))

/-! ### Sum -/

universe z

/-! ### More recursors -/

/-! ### Natural numbers -/

/-! ### Fin -/

end OAI.NumberTheory.Transcendence.Effective
end
end


