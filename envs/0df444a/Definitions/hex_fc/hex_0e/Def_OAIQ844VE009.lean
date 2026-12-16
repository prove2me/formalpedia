-- Prove2me | Definitions.hex_fc.hex_0e.Def_OAIQ844VE009
-- name    : OAIQ844VE009
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:44:49.299701+00:00
-- url     : https://prove2.me/theorems/fc0e6401-d141-56ff-aa3e-14d2b6179e6a
-- title:
--   Definitions bundle OAIQ844VE009 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 628 declarations of OpenAI's Lean: 474 definitions and 154 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_10`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_111`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_121`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_122`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_125`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_136`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_15`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_155`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_16`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_22`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_26`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_31`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_38`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_45`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_47`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_64`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_66`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_80`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_82`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_83`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_94`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_95`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_97`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_10`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_100`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_1142`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_119`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_13`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec23433_2402_1_140` and 434 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_Jacobian_AmbientJets`, `EffectiveVojta_Jacobian_ArchimedeanGain`, `EffectiveVojta_Jacobian_ChartCertificate`, `EffectiveVojta_Jacobian_ChartComplexity`, `EffectiveVojta_Jacobian_LabelLifts`, `EffectiveVojta_Jacobian_TargetLabel`, `EffectiveVojta_Jacobian_WittLengthThreshold`, `EffectiveVojta_Obstruction_Padding`, `Transcendence_Arith_Scl_Cuts`, `Transcendence_Arith_Scl_Rules`, `Transcendence_Arith_Scl_Search`, `Vojta_Geometry_Jacobian_AmbientBound`, `Vojta_Geometry_Jacobian_WittRetraction`, `Vojta_Geometry_JetCounting_Deviation`, `Vojta_Geometry_JetCounting_DimensionEstimate`, `Vojta_Geometry_JetCounting_ExponentialMoment`, `Vojta_Geometry_JetCounting_SimplexConcentration`, `Vojta_Geometry_JetCounting_TypicalMonomials`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE029`, `OAIQ844VE030`, `OAIQ844VE031`, `OAIQ844VE032` and `OAIQ844VE037`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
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
import Mathlib.Analysis.Normed.Ring.Basic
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_WittRetraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open MvPolynomial

variable {σ : Type} {p s : ℕ} [Fact p.Prime]

/-! ## Taylor through weight b with cleared scalar denominator -/

def wtNat (p : ℕ) (m : σ × Fin s →₀ ℕ) : ℕ :=
  Finsupp.weight (fun i => p ^ i.2.val) m

/-! ## Integer correction polynomials -/

lemma zmap {T S F : Type} [CommRing T] [CommRing S] [FunLike F T S]
    [RingHomClass F T S] (φ : F) (x : σ → T) (g : MvPolynomial σ ℤ) :
    φ (aeval x g) = aeval (fun i => φ (x i)) g := by
  refine (map_aeval x (φ : T →+* S) g).trans ?_
  rw [Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ S)]
  rfl

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_Jacobian_AmbientBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open MvPolynomial Filter

variable {I A : Type} (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)

open Sum (inl inr)

lemma zEval {T : Type} [CommRing T] (x : I → ℤ) (g : MvPolynomial I ℤ) :
    aeval (fun i => (x i : T)) g = ↑(eval x g) := by
  rw [← aeval_eq_eval]
  exact (zmap (Int.castRingHom T) ..).symm

lemma red_ne {x : ℤ} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, (x : ZMod p) ≠ 0 := by
  filter_upwards [eventually_gt_atTop x.natAbs] with p hp h
  apply hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) _)
  simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)

/-! ## Computing the charges -/

open Real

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

open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian

variable {p m T : ℕ} [Fact p.Prime]

variable {I : Type} [Fintype I]

variable {Z : MvPolynomial I ℤ}
  {N : I → MvPolynomial I ℤ}
variable {n δ : ℝ}
local notation "τ" => I ⊕ Option I
local notation "ix" => (Sum.inl : I → τ)
local notation "iy" => (fun i : I => Sum.inr (some i) : I → τ)
local notation "iw" => (Sum.inr none : τ)

variable (Z N) in
def err : τ → MvPolynomial τ ℤ
  | .inr (some i) => rename ix (N i) * X iw - rename ix Z * X (iy i)
  | .inr none => 0
  | .inl _ => 0

-- The correction E/Z puts us on the chart.
omit [Fintype I] in
lemma correct {R : Type} [CommRing R] (a c : τ → R)
    (hu : IsUnit (aeval (a ∘ ix) Z))
    (hc : ∀ j, aeval (a ∘ ix) Z * c j = aeval a (err Z N j)) :
    (a + c) ∘ ix = a ∘ ix ∧ (a + c) iw = a iw ∧
    ∃ b : I → R, (∀ i, (a + c) (iy i) = a iw * b i) ∧
      ∀ i, aeval (a ∘ ix) (N i) = aeval (a ∘ ix) Z * b i := by
  have fixed j (hj : err Z N j = 0) : (a + c) j = a j := by
    apply hu.mul_left_cancel
    rw [Pi.add_apply, mul_add, hc, hj, map_zero, add_zero]
  choose b hb using show ∀ i, ∃ b, aeval (a ∘ ix) (N i) = aeval (a ∘ ix) Z * b from fun _ =>
    hu.dvd
  refine ⟨_root_.funext fun _ => fixed _ rfl, fixed _ rfl, b, fun i => ?_, hb⟩
  apply hu.mul_left_cancel
  rw [Pi.add_apply, mul_add, hc, err, map_sub, map_mul, map_mul, aeval_rename, aeval_rename,
    aeval_X, aeval_X, add_sub_cancel, hb, mul_assoc, mul_comm (b i)]

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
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

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem max_rules (x y : ℝ) :
    x ≤ max x y ∧ y ≤ max x y ∧
    (x ≤ y → max x y = y) ∧ (y ≤ x → max x y = x) :=
  ⟨le_max_left .., le_max_right .., max_eq_right, max_eq_left⟩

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
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Search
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

theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Cuts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cut generation for `scl`

Consider the linear relaxation, which has logarithm variables as well
as the original ones, with some interactions (e.g., for an input
inequality we might have the corresponding log inequality; also, products
lead to linear relations among logs).

Imagine that our problem is unsatisfiable *because* of some dominance
situation: a quantity wins by order of magnitude (as seen looking at logs),
but it's required to be no more than some combination of losers. If the LP
has a feasible assignment, look for cuts to move it towards recognizing
such a conflict.

Basic rule, for positive p:
`0 < x → p*x ≤ y → L x + L p ≤ L y`
and variants for strict inequalities and signs. Choices of p (the "grid"):
powers of two, and coefficients from the diagram (helps with precision,
especially near equality).

Where the cuts come from:

* Take a known linear constraint. Consider each losing-side vs winning-side
  comparison that it suggests (using the model to handle signs), say
  `a x ≤ ∑ bᵢ yᵢ` with all positive. Allocate the budget a among
  the payers: try to choose pᵢ on the grid with
  `∑ bᵢ pᵢ ≤ a` such that
  `L yᵢ < L x + L pᵢ` in the model for all i.
  In a genuine solution that would give a contradiction by strict
  monotonicity of log (`yᵢ < pᵢ x`). In the model, at least one
  pair must violate a log comparison rule. Add candidate cuts for such
  comparisons.
* We don't do this exactly as described. E.g., allowing non-strict
  comparison, missing logs, setting some budget aside in case of sign
  changes. We try a uniform allocation first and favor cuts for clear-cut
  dominance situations.
* Cancellation is important. E.g., maybe one doesn't see the dominance
  situation until some other, even larger, terms cancel out. Consider
  not just raw constraints: work in sparse normal form modulo equalities
  (`Span`); also do some sparse Fourier–Motzkin.
* Earlier (`eager`) we also try deriving some log inequalities without
  waiting for a conflict: synchronize intervals (comparing to the unit);
  and look for simple situations involving sums where one can lift a
  comparison losing (say) a factor of two. Useful because in a nested
  situation, such liftings themselves lead to interesting linear constraints
  and we might want to take logs yet again.
* Other ideas include global search for severe discrepancies, and cuts from
  linear algebra on families of products (`Project`).

All heuristic, no expectation of completeness.
-/


/-!
# Perspective cuts

Suppose diagram terms include x and d*x, for a family of x's and
a common d > 0. These two lists should be on the same ray, so any
linear comparison between the x's should hold also between the d*x's
and conversely.

We generate candidates from known linear constraints. To increase
coverage, use linear algebra to test if their normalized forms (mod
known equalities) live in the relevant span.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Project

section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

theorem posLe (p : 0 < d) (h : x ≤ y) : a ≤ b := by rw [← e, ← f]; gcongr
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project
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

open MvPolynomial

variable {I A : Type}
  [Fintype I]
  [DecidableEq I]
  [Fintype A]

variable {n H : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_0 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a' b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_12 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.add_congr.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_13 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_14 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_18 :
    ∀ {a b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_gt.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_19 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a n → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2815))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_24 :
    NormedRing.{0} Int :=
  @NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 465))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_30 :
    MonoidWithZero.{0} Int :=
  @Semiring.toMonoidWithZero.{0} Int Int.instSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_31 :
    ∀ {a₁ a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_37 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8581))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_38 :
    ∀ (b : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) b :=
  @Mathlib.Tactic.Ring.Common.add_pf_zero_add.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_44 :
    ∀ (a₁ : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) b) :=
  @Mathlib.Tactic.Ring.Common.neg_mul.{0} Real Real.commRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_48 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_49 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_50 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) :=
  @Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_53 :
    ∀ {a b : Real} (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) a) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) b)) (nat_lit 0) :=
  @Mathlib.Tactic.Ring.Common.add_overlap_pf_zero.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_54 :
    ∀ {b : Real} (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) b → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_57 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_58 :
    ∀ {a₁ a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₁) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a₁ a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  @Mathlib.Tactic.Ring.Common.neg_add.{0} Real Real.commRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_59 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_66 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_69 :
    ∀ (a : Real → Real → Real), @Eq.{1} (Real → Real → Real) a a :=
  @Eq.refl.{1} (Real → Real → Real)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_72 :
    @Eq.{1} Int (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0)) :=
  @Eq.refl.{1} Int (Int.ofNat (nat_lit 0))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_76 :
    HMul.{0, 0, 0} Int Int Int → Int → Int → Int :=
  @HMul.hMul.{0, 0, 0} Int Int Int

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_80 :
    Norm.{0} Int :=
  @NormedRing.toNorm.{0} Int ec9403_3318_1_24

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_93 :
    ∀ {a b c : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) b c → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) a b) c :=
  @Mathlib.Tactic.Linarith.add_lt_of_neg_of_le.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_95 :
    ∀ {a b : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing))))) a b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  @Mathlib.Tactic.Linarith.sub_nonpos_of_le.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_101 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_110 :
    MulOneClass.{0} Int :=
  @MulZeroOneClass.toMulOneClass.{0} Int (@instMulZeroOneClassOfSemiring.{0} Int Int.instSemiring)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_140 :
    Int → Int → Int :=
  ec9403_3318_1_76 (@instHMul.{0} Int Int.instMul)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_148 :
    One.{0} Int :=
  @AddMonoidWithOne.toOne.{0} Int (@AddGroupWithOne.toAddMonoidWithOne.{0} Int (@Ring.toAddGroupWithOne.{0} Int Int.instRing))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_157 :
    MulOne.{0} Int :=
  @MulOneClass.toMulOne.{0} Int ec9403_3318_1_110

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_160 :
    Int → Real :=
  @Norm.norm.{0} Int ec9403_3318_1_80

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_165 :
    (A : Type) → Fintype.{0} A → (A → Int) → Int :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ @Finset.sum.{0, 0} A Int Int.instAddCommMonoid (@Finset.univ.{0} A ec_h2)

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

open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {I A : Type}
  [Fintype I]
  [DecidableEq I]
  [Fintype A]

variable {n H : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4095))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551615))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 36893488147419103231))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 18781))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 34359738367))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_45 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_47 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 11213))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_64 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 549755813887))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_66 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1337388945343942492159))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_80 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7265))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_82 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_83 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_93 :
    ∀ {a b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b :=
  @LT.lt.le.{0} Real Real.instPreorder

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_94 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 16))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_95 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 39))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_97 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2303))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_100 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_111 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1048575))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_121 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 133738894534394249215))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_122 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 657))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_125 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_128 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3327))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_132 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 524287))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_136 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 11817))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_139 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7137))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_140 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 135))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_143 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 22))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_150 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_155 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 19))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_156 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3839))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_161 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2047))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_162 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5887))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_TypicalMonomials
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Long jets: concentration + dimension count (statement)

For transformations of the positive-slot polynomials as below, construct a
nonzero simultaneous *image*, with typical monomials and low-cost coefficients
in every chart. Two key estimates:

* Concentration of row weights about a common value `D` on an energy simplex,
  with high moments controlling also the energy slack
  (cf. Main, lem:row-weights). We use energy `(2j-1)p^j`.
* Slow dimension growth for coefficients of bounded cost. Typical coordinates
  hence give large finite-dimensional spaces almost invariant under elementary
  transforms: the cost per output coefficient is small on typical monomials
  and the high moment controls the tail.

This module states a shared linear-algebra construction assuming the elementary
transition estimates; establishing those estimates and supplying the relevant
determinant twist are separate tasks.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open MvPolynomial

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]

/-- Exponents: row `i` and slot `j = j'+1` with `j' : Fin m`. -/
abbrev Exps (I : Type) (m : ℕ) := I × Fin m →₀ ℕ

variable {I : Type} {m : ℕ}

open Classical in
def rowWt (p : ℕ) (i : I) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0

/-- Shifted energy. -/
def shiftEn (p : ℕ) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => (2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1)

variable [Fintype I]

/-- Total deviation of row weights. -/
def dev (p : ℕ) (D : ℝ) (e : Exps I m) : ℝ :=
  ∑ i : I, |rowWt p i e - D|

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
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

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count
open MvPolynomial

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
  {u : MvPolynomial I k →ₐ[k] K} {d e : ℕ}

/-! ## Low-degree fractions -/

/-! ## Bounded generators -/

variable {c c' : ℕ} {b : ℝ}

variable [Fintype I] [DecidableEq I]

/-! ## Degree growth under elementary row operations -/

/-! ## Putting the charts together -/

/-- Bounds the number of generators, the number of charts and
the factorization lengths plus one. -/
@[expose] def generatorBound (n : ℕ) : ℕ :=
  4 * (n + 1) ^ 3

open Filter

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_Deviation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Deviation and internal concentration interface. -/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable {I : Type} [Fintype I] {m : ℕ}

/-- Deviation including the slack from an energy cap. -/
def err (p : ℕ) (D E : ℝ) (e : Exps I m) : ℝ :=
  dev p D e + (E - shiftEn p e)

def good (g : Finset (Exps I m)) (p : ℕ) (D E τ : ℝ) : Finset (Exps I m) :=
  g.filter fun e => err p D E e ≤ τ * D

/-- Concentration at one scale with an energy cap. The weighted count comparison
is phrased to include the cost of atypical coordinates. -/
def Concentrated (I : Type) [Fintype I] (m p : ℕ) (D b τ a c : ℝ) : Prop :=
  ∃ E : ℝ, ∃ g : Finset (Exps I m), (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
    a * ∑ e ∈ g, Real.exp (b * (err p D E e / D)) < c * (good g p D E τ).card

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_DimensionEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! From concentration to simultaneous small images. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open MvPolynomial Module Real

variable {I : Type} [Fintype I] {m p : ℕ} {D E δ τ H : ℝ} {g : Finset (Exps I m)}
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R] {S : Finset R}

variable {n : ℕ}

variable {α b : ℝ} {L : ℕ}

def reserve (L : ℕ) := (L+1)^(2*L+1) * L^2

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_ExponentialMoment
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponential moment by product geometric masses

Take rate `q` and independent geometrics in all slots, together with
an extra geometric on ℕ playing the role of slack. Give mass
`exp(-q * (energy + slack))` before normalization.

In `tilt_total` we bound the exponential moment of
`(q/2) * (deviation + slack)`, deviation counting one absolute value
per row around `D = (odd harmonic sum)/q`. This choice is natural
from the continuous analogue with exponentials replacing geometrics:
the row mean there is D. Our mgf estimate reduces entirely to geometric
series. We do both signs of each row deviation and use (a) smallness
of q to handle discreteness, (b) bounded sum of inverse squares.
The downstream argument will condition on energy+slack, giving a
*uniform* distribution on some energy simplex.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real

lemma hasSum_pair {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {u v : ℝ}
    (hf : HasSum f u) (hg : HasSum g v) :
    HasSum (fun x : ι × κ => f x.1 * g x.2) (u * v) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.abs hg.summable.abs)

lemma hasSum_table {ι κ : Type} [Fintype ι] {f : ι → κ → ℝ} {a : ι → ℝ}
    (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun x : ι → κ => ∏ i, f i (x i)) (∏ i, a i) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · simp
    simp_rw [Fintype.prod_eq_mul_prod_subtype_ne (α := ι) _ i]
    have z := ih _ (hn ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
      (fun j : {j // j ≠ i} => h j) rfl
    have hh := (Equiv.piSplitAt i (fun _ => κ)).hasSum_iff.mpr (hasSum_pair (h i) z)
    exact hh

/-- `Tilt f g c`: The mass exp(f) has finite positive sum and the
exponential moment of g against the normalized mass is bounded by c. -/
@[expose] def Tilt {α : Type} (f g : α → ℝ) (c : ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ HasSum (fun a => exp (f a)) x ∧
    HasSum (fun a => exp (f a + g a)) y ∧ y ≤ c * x

namespace Tilt

variable {α β : Type} {f g : α → ℝ} {c : ℝ}

lemma mono {d : ℝ} (h : Tilt f g c) (hle : c ≤ d) : Tilt f g d := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  exact ⟨_, _, hx, hx', hy', h.trans (by gcongr)⟩

lemma pair {f' g' : β → ℝ} {c' : ℝ} (h : Tilt f g c) (h' : Tilt f' g' c') :
    Tilt (fun a : α × β => f a.1 + f' a.2) (fun a => g a.1 + g' a.2) (c * c') := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨u, v, hu, hu', hv', h'⟩ := h'
  refine ⟨_, _, mul_pos hx hu, ?_, (hasSum_pair hy' hv').congr_fun ?_, ?_⟩
  · simp_rw [exp_add]
    exact (hasSum_pair hx' hu' :)
  · intro a
    rw [add_add_add_comm, exp_add]
  · rw [mul_mul_mul_comm]
    exact mul_le_mul h h' (hv'.nonneg fun _ => (exp_pos _).le)
      ((hy'.nonneg fun _ => (exp_pos _).le).trans h)

lemma table {ι : Type} [Fintype ι] {f g : ι → α → ℝ} {c : ι → ℝ}
    (h : ∀ i, Tilt (f i) (g i) (c i)) :
    Tilt (fun x : ι → α => ∑ i, f i (x i)) (fun x => ∑ i, g i (x i)) (∏ i, c i) := by
  choose x y hx hx' hy' h using h
  refine ⟨∏ i, x i, ∏ i, y i, Finset.prod_pos fun i _ => hx i, ?_, ?_, ?_⟩
  · simp_rw [exp_sum]
    exact (hasSum_table hx' :)
  · simp_rw [← Finset.sum_add_distrib, exp_sum]
    exact (hasSum_table hy' :)
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => (hy' i).nonneg fun _ => (exp_pos _).le)
      fun i _ => h i

lemma equiv (e : β ≃ α) {f' g' : β → ℝ} (h : Tilt f g c)
    (hf : ∀ b, f' b = f (e b)) (hg : ∀ b, g' b = g (e b)) : Tilt f' g' c := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  refine ⟨_, _, hx, ?_, ?_, h⟩
  · simp_rw [hf]
    exact (e.hasSum_iff.mpr hx' :)
  · simp_rw [hf, hg]
    exact (e.hasSum_iff.mpr hy' :)

lemma either {g₁ g₂ : α → ℝ} (h₁ : Tilt f g₁ c) (h₂ : Tilt f g₂ c)
    (hg : ∀ a, g a = g₁ a ∨ g a = g₂ a) : Tilt f g (2 * c) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h₁
  obtain ⟨u, v, _, hu', hv', h'⟩ := h₂
  obtain rfl := hx'.unique hu'
  have he : ∀ a, exp (f a + g a) ≤ exp (f a + g₁ a) + exp (f a + g₂ a) := by
    intro a
    rcases hg a with he|he
    · rw [he]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [he]; exact le_add_of_nonneg_left (exp_pos _).le
  have hs := hy'.add hv'
  have ht := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) he hs.summable
  refine ⟨_, _, hx, hx', ht.hasSum, (ht.tsum_le_tsum he hs.summable).trans ?_⟩
  rw [hs.tsum_eq, mul_assoc, two_mul]
  exact add_le_add h h'

end Tilt

def Z (a : ℝ) : ℝ := (1 - exp (-a))⁻¹

lemma base_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - exp (-a) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))

lemma Z_pos {a : ℝ} (ha : 0 < a) : 0 < Z a := inv_pos.mpr (base_pos ha)

lemma hasSum_Z {a : ℝ} (ha : 0 < a) : HasSum (fun n : ℕ => exp (-(n * a))) (Z a) := by
  simp_rw [← mul_neg, exp_nat_mul]
  exact hasSum_geometric_of_lt_one (exp_pos _).le (sub_pos.mp (base_pos ha))

lemma Z_lo {a : ℝ} (ha : 0 < a) : 1/a ≤ Z a := by
  simpa only [Z, one_div] using one_div_le_one_div_of_le (base_pos ha)
    (show 1 - exp (-a) ≤ a by linarith [add_one_le_exp (-a)])

lemma Z_hi {a : ℝ} (ha : 0 < a) : Z a ≤ exp a / a := by
  rw [Z, inv_eq_one_div, div_le_div_iff₀ (base_pos ha) ha, one_mul,
    mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
  exact le_sub_iff_add_le.mpr (add_one_le_exp a)

lemma tilt_correction (t : ℝ) (ht : t ≤ 1/2) :
    1 / (1 - t) ≤ exp (t + 2*t^2) := by
  apply le_trans _ (add_one_le_exp _)
  rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
  have : 0 ≤ t^2 * (1 - 2*t) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

lemma tilt_slot {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ 1/2) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => t*(n*a-1)) (exp (2*t^2 + 2*a)) := by
  rw [abs_le] at ht
  have ht' : 0 < 1 - t := by linarith
  have ha' := mul_pos ha ht'
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, ((hasSum_Z ha').mul_left (exp (-t))).congr_fun ?_, ?_⟩
  · intro n
    rw [← exp_add]
    congr 1
    ring
  calc
    _ ≤ exp (-t) * (exp (a*(1-t)) / (a*(1-t))) := by gcongr; exact Z_hi ha'
    _ = exp (-t) * (exp (a*(1-t)) * (1/a) * (1/(1-t))) := by
      rw [div_mul_eq_div_div, mul_one_div, mul_one_div]
    _ ≤ exp (-t) * (exp (a*2) * Z a * exp (t + 2*t^2)) := by
      have := Z_pos ha
      gcongr
      · linarith
      · exact Z_lo ha
      · exact tilt_correction t ht.2
    _ = exp (2*t^2 + 2*a) * Z a := by
      rw [show 2*t^2 + 2*a = -t + (a*2 + (t + 2*t^2)) by ring, exp_add (-t), exp_add (a*2)]
      ring

lemma Z_half {a : ℝ} (ha : 0 < a) : Z (a/2) ≤ 2 * Z a := by
  rw [Z, Z, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (base_pos (by positivity)) (base_pos ha)]
  rw [show -a = -(a/2) + -(a/2) by ring, exp_add]
  linarith [sq_nonneg (1 - exp (-(a/2)))]

lemma tilt_slack {a : ℝ} (ha : 0 < a) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => n*a/2) 2 := by
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, (hasSum_Z (half_pos ha)).congr_fun ?_, Z_half ha⟩
  intro n; congr 1; ring

variable {I : Type} [Fintype I] {m : ℕ}

@[expose] def oddH (m : ℕ) : ℝ := ∑ j : Fin m, 1 / (2*(j.val : ℝ) + 1)

def signRate (s : ℝ) (j : Fin m) : ℝ := s / (2*(j.val : ℝ) + 1)
def factor (q : ℝ) (p : ℕ) (j : Fin m) : ℝ :=
  q * (2*(j.val : ℝ) + 1) * (p : ℝ)^(j.val+1)

lemma signRate_le {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) : |signRate s j| ≤ 1/2 := by
  rw [signRate, abs_div]
  apply le_trans _ hs
  exact div_le_self (abs_nonneg _) ((le_add_of_nonneg_left (by positivity)).trans (le_abs_self _))

lemma signRate_sq {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) :
    2 * signRate s j ^ 2 ≤ 1 / (j.val + 1 : ℝ) - 1 / (j.val + 2 : ℝ) := by
  rw [signRate, div_pow, ← mul_div_assoc]
  have hs' : 2 * s^2 ≤ 1/2 := by nlinarith [sq_abs s, abs_nonneg s]
  apply le_trans (div_le_div_of_nonneg_right hs' (sq_nonneg _))
  field_simp
  have : 0 ≤ (j.val : ℝ) := by positivity
  nlinarith

lemma signRate_sum {s : ℝ} (hs : |s| ≤ 1/2) :
    ∑ j : Fin m, 2 * signRate s j ^ 2 ≤ 1 := by
  let f : ℕ → ℝ := fun j => 1 / (j + 1 : ℝ)
  calc
    _ ≤ ∑ j : Fin m, (f j.val - f (j.val+1)) := Finset.sum_le_sum fun j _ => by
          simpa [f, add_assoc, one_add_one_eq_two] using signRate_sq hs j
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), Finset.sum_range_sub']
      exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])

variable {p : ℕ} {q : ℝ}

lemma factor_pos (hp : 0 < p) (hq : 0 < q) (j : Fin m) : 0 < factor q p j := by
  unfold factor; positivity

lemma factor_sum (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) : ∑ j : Fin m, 2 * factor q p j ≤ 4 := by
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  calc
    _ ≤ ∑ _j : Fin m, 2 * (q * (2*m) * (p : ℝ)^m) := Finset.sum_le_sum fun j _ => by
      have : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
      unfold factor
      gcongr
      · linarith
      · exact j.isLt
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith

def rowBase (q : ℝ) (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, -(x j * factor q p j)

def rowVal (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, x j * (p : ℝ)^(j.val+1)

lemma tilt_signed {D s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) (hs : |s| ≤ 1/2) :
    Tilt (rowBase (m := m) q p) (fun x => s * (q * (rowVal p x - D))) (exp 5) := by
  have h := Tilt.table fun j : Fin m => tilt_slot (factor_pos hp hq j) (signRate_le hs j)
  refine (Tilt.equiv (Equiv.refl _) h (fun _ => rfl) ?_).mono ?_
  · intro x
    rw [Equiv.refl_apply, mul_sub q, hD, rowVal, oddH, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold factor signRate
    field_simp
  · rw [← exp_sum, Finset.sum_add_distrib]
    exact exp_le_exp.mpr
      ((add_le_add (signRate_sum hs) (factor_sum hp hq small)).trans (by norm_num))

lemma tilt_row {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (rowBase (m := m) q p) (fun x => q/2 * |rowVal p x - D|) (2 * exp 5) := by
  refine Tilt.either
    (tilt_signed hp hq small hD (s := 1/2) (by norm_num))
    (tilt_signed hp hq small hD (s := -1/2) (by norm_num)) ?_
  intro x
  rcases abs_choice (rowVal p x - D) with h|h
  · left; rw [h]; ring
  · right; rw [h]; ring

def tableEquiv : Exps I m ≃ (I → Fin m → ℕ) :=
  Finsupp.equivFunOnFinite.trans (Equiv.curry _ _ _)

@[expose] def natEnergy (p : ℕ) (e : Exps I m) : ℕ :=
  ∑ s, e s * ((2 * s.2.val + 1) * p^(s.2.val+1))

lemma cast_natEnergy (p : ℕ) (e : Exps I m) : (natEnergy p e : ℝ) = shiftEn p e := by
  rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [natEnergy]

@[expose] def total (p : ℕ) (x : Exps I m × ℕ) : ℕ := natEnergy p x.1 + x.2

@[expose] def bound (I : Type) [Fintype I] : ℝ := (2 * exp 5)^Fintype.card I * 2

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_SimplexConcentration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concentration on a weighted simplex

Condition the moment bound on fixed energy plus slack. Some fiber has
uniformly bounded average exp((q/2) err). Since q D → ∞ (harmonic
series), this gives arbitrarily tight concentration even with any
fixed exponential penalty on err/D.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real

lemma positive_fiber {α β : Type} (g : α → β) {f : α → ℝ} {x : ℝ}
    (h : HasSum f x) (hx : 0 < x) :
    ∃ b, 0 < ∑' a : {a // g a = b}, f a := by
  by_contra! hn
  exact hx.not_ge ((h.tsum_fiberwise g).nonpos hn)

lemma condition {α β : Type} (w : α → β) (f : β → ℝ) (g : α → ℝ) {c : ℝ}
    (h : Tilt (fun a => f (w a)) g c) :
    ∃ b, ∃ _ : Fintype {a // w a = b},
      0 < ∑ a : {a // w a = b}, (c + 1 - exp (g a)) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨b, hb⟩ := positive_fiber w ((hx'.mul_left (c+1)).sub hy') (by linarith)
  have : Finite {a // w a = b} := by
    by_contra! hinf
    apply exp_ne_zero (f b)
    rw [← summable_const_iff (β := {a // w a = b})]
    refine (hx'.summable.subtype (fun a => w a = b)).congr fun a => ?_
    exact congrArg (fun y => exp (f y)) a.property
  let := Fintype.ofFinite {a // w a = b}
  refine ⟨b, inferInstance, (mul_pos_iff_of_pos_left (exp_pos (f b))).mp ?_⟩
  rw [Finset.mul_sum]
  rw [tsum_fintype] at hb
  apply lt_of_lt_of_eq hb
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [a.property, exp_add]
  ring

variable {I : Type} [Fintype I] {m p : ℕ} {D q : ℝ}

def proj (t : ℕ) : {x : Exps I m × ℕ // total p x = t} ↪ Exps I m where
  toFun x := x.val.1
  inj' := by
    rintro ⟨⟨e, n⟩, hn⟩ ⟨⟨f, l⟩, hl⟩ (hef : e = f)
    subst f
    have : n = l := Nat.add_left_cancel (hn.trans hl.symm)
    subst l
    rfl

variable {a b c τ θ B : ℝ}

lemma charge {x z : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hx : x ≤ θ * z) (y : ℝ) (hy : 1 ≤ y + θ * exp z) :
    (a+c) * θ * (B - exp z) ≤ c * y - a * exp x := by
  have hexp : exp x ≤ 1 + θ * exp z := by
    apply (exp_le_exp.mpr hx).trans
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ z)
      (sub_nonneg.mpr hθ') hθ.le (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
    exact h.trans (add_le_add_left (sub_le_self _ hθ.le) _)
  have h₁ := mul_le_mul_of_nonneg_left hy hc.le
  have h₂ := mul_le_mul_of_nonneg_left hexp ha
  linarith

lemma charge_err {r : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hq : 0 < q) (hD : 0 < D)
    (hb : b ≤ θ * (q*D) / 2) (hτ : 1 ≤ θ * (q*D) / 2 * τ) (hr : 0 ≤ r) :
    (a+c) * θ * (B - exp (q/2 * r)) ≤
      c * (if r ≤ τ*D then 1 else 0) - a * exp (b * (r / D)) := by
  apply charge ha hc hθ hθ' hcost
  · calc
      _ ≤ θ * (q*D) / 2 * (r / D) := by gcongr
      _ = _ := by field_simp
  · split
    · exact le_add_of_nonneg_right (by positivity)
    · next hr =>
      rw [zero_add]
      calc
        _ ≤ θ * (q/2 * (τ*D)) := hτ.trans_eq (by ring)
        _ ≤ θ * (q/2 * r) := by gcongr; exact le_of_not_ge hr
        _ ≤ _ := by
          gcongr
          exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

open Filter

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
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

lemma odd_lower (m : ℕ) : log m ≤ 2 * oddH m := by
  refine (log_le_harmonic_floor m (Nat.cast_nonneg _)).trans ?_
  rw [Nat.floor_natCast, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2 * (j : ℝ) + 1)),
    Finset.mul_sum, harmonic]
  push_cast
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← one_div, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma odd_upper (m : ℕ) : oddH m ≤ m := by
  calc
    _ ≤ ∑ _i : Fin m, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ =>
        (div_le_one (by positivity)).mpr (by simp)
    _ = _ := by simp

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_18 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_28 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_18 L

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_32 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_46 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_50 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_52 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_75 :
    Nat → Nat → Nat :=
  @HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_77 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_88 :
    Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_106 :
    Real :=
  ec76064_1669_1_18 ec76064_1669_1_32

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_109 :
    Real :=
  ec76064_1669_1_18 ec76064_1669_1_50

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_199 :
    Nat → Nat → Nat :=
  @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_202 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_226 :
    Nat → Nat :=
  fun (L : Nat) ↦ ec76064_1669_1_88 L ec76064_1669_1_50

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_240 :
    Nat → Nat :=
  fun (L : Nat) ↦ ec76064_1669_1_75 ec76064_1669_1_32 L

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_257 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_18 (ec76064_1669_1_240 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_258 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_18 (ec76064_1669_1_226 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_270 :
    Nat → Nat :=
  fun (L : Nat) ↦ ec76064_1669_1_199 L ec76064_1669_1_32

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_271 :
    Real → Real :=
  fun (B : Real) ↦ ec76064_1669_1_202 B ec76064_1669_1_46

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_276 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec76064_1669_1_46)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_283 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_77 ec76064_1669_1_106 (ec76064_1669_1_28 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_286 :
    Real → Real :=
  fun (B : Real) ↦ Real.exp (ec76064_1669_1_271 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_295 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_202 (ec76064_1669_1_28 L) ec76064_1669_1_32

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_299 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_18 (ec76064_1669_1_270 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_326 :
    Nat → Nat :=
  fun (L : Nat) ↦ ec76064_1669_1_88 (ec76064_1669_1_240 L) ec76064_1669_1_50

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_346 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_18 (ec76064_1669_1_326 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_397 :
    Nat → Real → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_77 (ec76064_1669_1_346 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_484 :
    Nat → Nat :=
  fun (L : Nat) ↦ ec76064_1669_1_199 (ec76064_1669_1_226 L) (ec76064_1669_1_326 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_492 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_202 (ec76064_1669_1_258 L) (ec76064_1669_1_326 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_497 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_18 (ec76064_1669_1_484 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_573 :
    Nat → Real → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_77 (ec76064_1669_1_497 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_629 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_18 (ec76064_1669_1_75 (ec76064_1669_1_484 L) (ec76064_1669_1_270 L))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_632 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_1669_1_573 L (ec76064_1669_1_299 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_1 :
    [self : OfNat.{0} Real (nat_lit 2)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_36 :
    (I : Type) → Fintype.{0} I → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @Fintype.card.{0} I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_44 :
    [Nat.AtLeastTwo (nat_lit 2)] → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_79 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_95 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_108 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @Nat.cast.{0} Real Real.instNatCast (ec76064_1803_1_36 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_139 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_196 :
    Real :=
  @ec76064_1803_1_1 (@ec76064_1803_1_44 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_203 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_227 :
    Real :=
  Real.exp ec76064_1803_1_203

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_394 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_417 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_139 (ec76064_1803_1_108 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_525 :
    Real → Real :=
  fun (B : Real) ↦ ec76064_1803_1_394 B ec76064_1803_1_79

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_533 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec76064_1803_1_79)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_542 :
    Real → Real :=
  fun (B : Real) ↦ Real.exp (ec76064_1803_1_525 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_595 :
    Real :=
  ec76064_1803_1_139 ec76064_1803_1_196 ec76064_1803_1_227

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_732 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_394 ec76064_1803_1_595 (ec76064_1803_1_36 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_813 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_139 (ec76064_1803_1_732 I ec_h0) ec76064_1803_1_196

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_3 :
    [self : OfNat.{0} Real (nat_lit 2)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_26 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_34 :
    [Pow.{0, 0} Real Nat] → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_41 :
    [NatCast.{0} Real] → [Nat.AtLeastTwo (nat_lit 2)] → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_63 :
    [self : OfNat.{0} Real (nat_lit 1)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_85 :
    [self : HDiv.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_86 :
    [self : HMul.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_87 :
    [self : HAdd.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_96 :
    [self : HSub.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_97 :
    [self : HPow.{0, 0, 0} Real Nat Real] → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_111 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_138 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_150 :
    Real :=
  @ec76064_2162_1_63 (@One.toOfNat1.{0} Real Real.instOne)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_171 :
    Real → Real → Real :=
  @ec76064_2162_1_86 (@instHMul.{0} Real Real.instMul)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_182 :
    Real → Real → Real :=
  @ec76064_2162_1_96 (@instHSub.{0} Real Real.instSub)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_198 :
    Real → Real → Real :=
  @ec76064_2162_1_87 (@instHAdd.{0} Real Real.instAdd)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_214 :
    Real → Real → Real :=
  fun (b : Real) ↦ ec76064_2162_1_171 b

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_237 :
    Real → Real → Real :=
  fun (R : Real) ↦ ec76064_2162_1_171 R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_446 :
    Real → Real :=
  ec76064_2162_1_171 ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_478 :
    Real → Nat → Real :=
  fun (K : Real) ↦ @ec76064_2162_1_97 (@ec76064_2162_1_34 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_490 :
    Real → Real :=
  fun (M : Real) ↦ ec76064_2162_1_198 M ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_491 :
    Real → Real :=
  fun (R : Real) ↦ ec76064_2162_1_198 R ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_515 :
    Real → Real :=
  @ec76064_2162_1_85 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) ec76064_2162_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_579 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_2162_1_478 K ec76064_2162_1_138

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_580 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_2162_1_478 K ec76064_2162_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_585 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec76064_2162_1_138)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_629 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_2162_1_26 (ec76064_2162_1_580 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_631 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_2162_1_26 (ec76064_2162_1_579 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_643 :
    Real → Real → Real :=
  fun (M : Real) ↦ ec76064_2162_1_171 (ec76064_2162_1_490 M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_795 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_2162_1_515 (ec76064_2162_1_579 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_800 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_2162_1_446 (ec76064_2162_1_629 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_803 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_2162_1_446 (ec76064_2162_1_631 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_899 :
    Real → Real → Real :=
  fun (K b : Real) ↦ ec76064_2162_1_214 b (ec76064_2162_1_795 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_915 :
    Real → Real → Real :=
  fun (K b : Real) ↦ Real.exp (ec76064_2162_1_899 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_932 :
    Real → Real → Real :=
  fun (K b : Real) ↦ @abs.{0} Real Real.lattice Real.instAddGroup (ec76064_2162_1_899 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1029 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_237 R (ec76064_2162_1_915 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1053 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_237 R (ec76064_2162_1_932 K b)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1164 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_182 (ec76064_2162_1_1029 K b R) R

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1255 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_198 (ec76064_2162_1_1029 K b R) (ec76064_2162_1_491 R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1306 :
    Real → Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_171 (ec76064_2162_1_1255 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1370 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_643 M (ec76064_2162_1_1255 K b R)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1393 :
    Real → Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_171 (ec76064_2162_1_1370 K b R M)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1430 :
    Real → Real → Real → Real :=
  fun (K b R : Real) ↦ ec76064_2162_1_1306 K b R (ec76064_2162_1_795 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1458 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1393 K b R M (ec76064_2162_1_631 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_1501 :
    Real → Real → Real → Real → Real :=
  fun (K b R M : Real) ↦ ec76064_2162_1_171 (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M)

omit [Fintype I] in
theorem ec76064_3062_1_1 :
    ∀ {a b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a c :=
  @LE.le.trans.{0} Real Real.instPreorder

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_2 :
    [self : OfNat.{0} Real (nat_lit 2)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

omit [Fintype I] in
theorem ec76064_3062_1_3 :
    ∀ (a₁ : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) b) :=
  @Mathlib.Tactic.Ring.Common.neg_mul.{0} Real Real.commRing

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_4 :
    [self : OfNat.{0} Nat (nat_lit 0)] → Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_5 :
    Semiring.{0} Nat :=
  @CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring

omit [Fintype I] in
theorem ec76064_3062_1_6 :
    ∀ {a₁ a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_3062_1_7 :
    ∀ (a : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.mul_zero.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_3062_1_9 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.mul_congr.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_10 :
    [self : OfNat.{0} Real (nat_lit 0)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_12 :
    [NatCast.{0} Real] → [Nat.AtLeastTwo (nat_lit 2)] → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2)

omit [Fintype I] in
theorem ec76064_3062_1_14 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a' b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_15 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_3062_1_17 :
    ∀ {a : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (nat_lit 0) → @Eq.{1} Real a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_3062_1_19 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.add_congr.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_3062_1_22 :
    ∀ (b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.zero_mul.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_3062_1_23 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

omit [Fintype I] in
theorem ec76064_3062_1_24 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_25 :
    Semifield.{0} Real :=
  @Field.toSemifield.{0} Real Real.instField

omit [Fintype I] in
theorem ec76064_3062_1_26 :
    ∀ {a b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @Mathlib.Tactic.Ring.Common.mul_add.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_3062_1_27 :
    @Eq.{1} Bool Bool.false Bool.false :=
  @Eq.refl.{1} Bool Bool.false

omit [Fintype I] in
theorem ec76064_3062_1_30 :
    ∀ (b : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) b :=
  @Mathlib.Tactic.Ring.Common.add_pf_zero_add.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_31 :
    [self : OfNat.{0} Real (nat_lit 10)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_32 :
    Semiring.{0} Real :=
  @Ring.toSemiring.{0} Real Real.instRing

omit [Fintype I] in
theorem ec76064_3062_1_33 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a n → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_34 :
    [self : OfNat.{0} Real (nat_lit 1)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

omit [Fintype I] in
theorem ec76064_3062_1_39 :
    ∀ {a₁ a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) b) d :=
  @Mathlib.Tactic.Ring.Common.add_mul.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_3062_1_41 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing

omit [Fintype I] in
theorem ec76064_3062_1_42 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) :=
  @Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_44 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_45 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fintype I] in
theorem ec76064_3062_1_49 :
    ∀ {a b : Real} (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) a) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) b)) (nat_lit 0) :=
  @Mathlib.Tactic.Ring.Common.add_overlap_pf_zero.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_50 :
    [Pow.{0, 0} Real Nat] → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_53 :
    Real → Real → Prop :=
  @LE.le.{0} Real Real.instLE

omit [Fintype I] in
theorem ec76064_3062_1_54 :
    ∀ {b : Real} (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) b → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_56 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_57 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real Real.semiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_58 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

omit [Fintype I] in
theorem ec76064_3062_1_60 :
    ∀ {a₁ a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₁) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a₁ a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  @Mathlib.Tactic.Ring.Common.neg_add.{0} Real Real.commRing

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_61 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_63 :
    [NatCast.{0} Real] → [Nat.AtLeastTwo (nat_lit 10)] → OfNat.{0} Real (nat_lit 10) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 10)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_65 :
    [self : HDiv.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real

omit [Fintype I] in
theorem ec76064_3062_1_67 :
    @Eq.{1} Int (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0)) :=
  @Eq.refl.{1} Int (Int.ofNat (nat_lit 0))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_68 :
    [self : HMul.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_70 :
    Nat → Real :=
  fun (p : Nat) ↦ ec76064_3062_1_45 p

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_72 :
    [self : HPow.{0, 0, 0} Real Nat Real] → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_73 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_45 m

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_76 :
    [self : HAdd.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit [Fintype I] in
theorem ec76064_3062_1_77 :
    ∀ (K : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) K a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) K a₂) b) :=
  fun (K : Real) ↦ ec76064_3062_1_3 K

omit [Fintype I] in
theorem ec76064_3062_1_79 :
    ∀ (a : Real → Real → Real), @Eq.{1} (Real → Real → Real) a a :=
  @Eq.refl.{1} (Real → Real → Real)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_80 :
    [self : HAdd.{0, 0, 0} Nat Nat Nat] → Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_82 :
    Nat :=
  @ec76064_3062_1_4 (instOfNatNat (nat_lit 0))

omit [Fintype I] in
theorem ec76064_3062_1_83 :
    ∀ {a b : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing))))) a b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  @Mathlib.Tactic.Linarith.sub_nonpos_of_le.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing

omit [Fintype I] in
theorem ec76064_3062_1_85 :
    @PosMulStrictMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_89 :
    Distrib.{0} Nat :=
  @instDistribOfSemiring.{0} Nat ec76064_3062_1_5

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_92 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_94 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_95 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_97 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec76064_3062_1_15

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_99 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real ec76064_3062_1_61

omit [Fintype I] in
theorem ec76064_3062_1_101 :
    @ZeroLEOneClass.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@AddMonoidWithOne.toOne.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)))) (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) :=
  @IsStrictOrderedRing.toZeroLEOneClass.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_102 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_104 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_106 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_109 :
    CommGroupWithZero.{0} Real :=
  @Semifield.toCommGroupWithZero.{0} Real ec76064_3062_1_25

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_112 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fintype I] in
theorem ec76064_3062_1_113 :
    ∀ {a b c : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) b c → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) a b) c :=
  @Mathlib.Tactic.Linarith.add_lt_of_neg_of_le.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_116 :
    Nat → Real :=
  fun (m : Nat) ↦ Real.log (ec76064_3062_1_73 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_118 :
    Zero.{0} Real :=
  @MulZeroClass.toZero.{0} Real ec76064_3062_1_58

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_123 :
    Real :=
  @ec76064_3062_1_34 (@One.toOfNat1.{0} Real Real.instOne)

omit [Fintype I] in
theorem ec76064_3062_1_124 :
    ∀ (m : Nat), @Eq.{1} Real (ec76064_3062_1_73 m) (ec76064_3062_1_73 m) :=
  fun (m : Nat) ↦ @rfl.{1} Real (ec76064_3062_1_73 m)

omit [Fintype I] in
theorem ec76064_3062_1_125 :
    ∀ {a : Real} [@PosMulStrictMono.{0} Real (@MulZeroClass.toMul.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))) (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))) (@PartialOrder.toPreorder.{0} Real Real.partialOrder)] [@ZeroLEOneClass.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))) (@MulOne.toOne.{0} Real (@MulOneClass.toMulOne.{0} Real (@MulZeroOneClass.toMulOneClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring))))) (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder))], @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))))) a → ∀ (n : Nat), @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring))))) a n) :=
  @pow_pos.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring) Real.partialOrder

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_126 :
    Nat → Bool :=
  Nat.ble ec76064_3062_1_112

omit [Fintype I] in
theorem ec76064_3062_1_129 :
    @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec76064_3062_1_82 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instNeZeroSucc ec76064_3062_1_82

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_131 :
    Real :=
  @ec76064_3062_1_10 (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_133 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_140 :
    GroupWithZero.{0} Real :=
  @DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec76064_3062_1_25)

omit [Fintype I] in
theorem ec76064_3062_1_145 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec76064_3062_1_99) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_3062_1_99 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec76064_3062_1_99

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_150 :
    Real → Real → Real :=
  @ec76064_3062_1_68 (@instHMul.{0} Real Real.instMul)

omit [Fintype I] in
theorem ec76064_3062_1_153 :
    @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec76064_3062_1_99) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec76064_3062_1_99)))))) :=
  @Nat.cast_zero.{0} Real ec76064_3062_1_99

omit [Fintype I] in
theorem ec76064_3062_1_154 :
    @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec76064_3062_1_99) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec76064_3062_1_99))) :=
  @Nat.cast_one.{0} Real ec76064_3062_1_99

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_158 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_159 :
    Real → Real → Prop :=
  @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec76064_3062_1_56)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_162 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec76064_3062_1_99

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_165 :
    Nat → Nat → Nat :=
  @ec76064_3062_1_80 (@instHAdd.{0} Nat instAddNat)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_167 :
    Int → Real :=
  @Int.rawCast.{0} Real ec76064_3062_1_133

omit [Fintype I] in
theorem ec76064_3062_1_170 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_3062_1_133 (@Int.rawCast.{0} Real ec76064_3062_1_133 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec76064_3062_1_133

omit [Fintype I] in
theorem ec76064_3062_1_174 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_3062_1_133 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec76064_3062_1_133)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec76064_3062_1_133

omit [Fintype I] in
theorem ec76064_3062_1_179 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec76064_3062_1_133)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_3062_1_133 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec76064_3062_1_133

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_186 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec76064_3062_1_158

omit [Fintype I] in
theorem ec76064_3062_1_187 :
    Not (@LT.lt.{0} Real (@Preorder.toLT.{0} Real Real.instPreorder) ec76064_3062_1_131 ec76064_3062_1_131) :=
  @Mathlib.Tactic.Linarith.lt_irrefl.{0} Real Real.instPreorder ec76064_3062_1_131

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_188 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76064_3062_1_15))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_193 :
    AddMonoidWithOne.{0} Nat :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat ec76064_3062_1_5))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_197 :
    Real → Real → Prop :=
  @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder)))

omit [Fintype I] in
theorem ec76064_3062_1_201 :
    ∀ {b : Real}, Not (@LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) b ec76064_3062_1_131) → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec76064_3062_1_131 b :=
  @lt_of_not_ge.{0} Real Real.linearOrder ec76064_3062_1_131

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_203 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_150 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_221 :
    Real → Real → Real :=
  @ec76064_3062_1_65 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

omit [Fintype I] in
theorem ec76064_3062_1_225 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_3062_1_133 (@Int.rawCast.{0} Real ec76064_3062_1_133 (Int.negOfNat (nat_lit 1))) (Int.negOfNat (nat_lit 1)) :=
  ec76064_3062_1_170 (Int.negOfNat (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_226 :
    Real :=
  ec76064_3062_1_167 (Int.negOfNat (nat_lit 10))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_227 :
    Real :=
  ec76064_3062_1_167 (Int.negOfNat (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_229 :
    Real :=
  @ec76064_3062_1_10 (@Zero.toOfNat0.{0} Real ec76064_3062_1_118)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_231 :
    Real :=
  ec76064_3062_1_167 (Int.negOfNat (nat_lit 2))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_239 :
    Real → Real → Real :=
  @ec76064_3062_1_76 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec76064_3062_1_57))

omit [Fintype I] in
theorem ec76064_3062_1_244 :
    @CharZero.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76064_3062_1_32))) :=
  @FloorSemiring.instCharZero.{0} Real ec76064_3062_1_32 Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing)

omit [Fintype I] in
theorem ec76064_3062_1_246 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Nat ec76064_3062_1_193 (@Nat.rawCast.{0} Nat ec76064_3062_1_193 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Nat ec76064_3062_1_193

omit [Fintype I] in
theorem ec76064_3062_1_247 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_3062_1_188 (@Nat.rawCast.{0} Real ec76064_3062_1_188 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec76064_3062_1_188

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_251 :
    Real → Real → Real :=
  @ec76064_3062_1_68 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec76064_3062_1_57))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_262 :
    Real → Real → Real :=
  @ec76064_3062_1_76 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real Real.instAddMonoid)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_265 :
    Nat → Nat :=
  @Nat.rawCast.{0} Nat ec76064_3062_1_193

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_266 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec76064_3062_1_188

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_270 :
    Real :=
  ec76064_3062_1_266 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_271 :
    Real :=
  ec76064_3062_1_266 (nat_lit 2)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_274 :
    Nat :=
  ec76064_3062_1_265 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_275 :
    Nat :=
  ec76064_3062_1_265 (nat_lit 20)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_279 :
    Real :=
  @ec76064_3062_1_10 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real Real.instMonoidWithZero))))

omit [Fintype I] in
theorem ec76064_3062_1_280 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_3062_1_188 (@Nat.rawCast.{0} Real ec76064_3062_1_188 (nat_lit 1)) (nat_lit 1) :=
  ec76064_3062_1_247 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_283 :
    Real :=
  ec76064_3062_1_266 (nat_lit 10)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_284 :
    Real :=
  @ec76064_3062_1_10 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec76064_3062_1_15)))

omit [Fintype I] in
theorem ec76064_3062_1_285 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_3062_1_188 (@Nat.rawCast.{0} Real ec76064_3062_1_188 (nat_lit 2)) (nat_lit 2) :=
  ec76064_3062_1_247 (nat_lit 2)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_286 :
    Real :=
  @ec76064_3062_1_10 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec76064_3062_1_32)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_288 :
    Real → Nat → Real :=
  @ec76064_3062_1_72 (@ec76064_3062_1_50 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_293 :
    Real → Real → Real :=
  @ec76064_3062_1_68 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec76064_3062_1_32)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_296 :
    Real → Prop :=
  ec76064_3062_1_159 ec76064_3062_1_131

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_299 :
    Real → Nat → Real :=
  fun (K : Real) ↦ ec76064_3062_1_288 K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_308 :
    Real → Real → Real :=
  @ec76064_3062_1_76 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec76064_3062_1_97))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_311 :
    Real → Real → Real :=
  @ec76064_3062_1_68 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec76064_3062_1_97))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_312 :
    Nat → Nat → Nat :=
  @HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat (@Distrib.toMul.{0} Nat ec76064_3062_1_89))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_317 :
    Real :=
  @ec76064_3062_1_34 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec76064_3062_1_158))

omit [Fintype I] in
theorem ec76064_3062_1_318 :
    @Eq.{1} Real ec76064_3062_1_270 ec76064_3062_1_270 :=
  @rfl.{1} Real ec76064_3062_1_270

omit [Fintype I] in
theorem ec76064_3062_1_320 :
    @Eq.{1} Nat ec76064_3062_1_274 ec76064_3062_1_274 :=
  @rfl.{1} Nat ec76064_3062_1_274

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_322 :
    Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real ec76064_3062_1_61))))

omit [Fintype I] in
theorem ec76064_3062_1_328 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_3062_1_284 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec76064_3062_1_284) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_lt.{0} Real Real.instCommSemiring ec76064_3062_1_284

omit [Fintype I] in
theorem ec76064_3062_1_338 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) ec76064_3062_1_284) ec76064_3062_1_284 :=
  ec76064_3062_1_30 ec76064_3062_1_284

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_341 :
    Real → Nat → Real :=
  @ec76064_3062_1_72 (@ec76064_3062_1_50 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec76064_3062_1_15))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_342 :
    Nat → Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_288 (ec76064_3062_1_73 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_347 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_288 (ec76064_3062_1_70 p) m

omit [Fintype I] in
theorem ec76064_3062_1_352 :
    @Eq.{1} Real (@ec76064_3062_1_2 (@ec76064_3062_1_12 ec76064_3062_1_162 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))) (@ec76064_3062_1_2 (@ec76064_3062_1_12 ec76064_3062_1_162 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0)))) :=
  @Eq.refl.{1} Real (@ec76064_3062_1_2 (@ec76064_3062_1_12 ec76064_3062_1_162 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 0))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_353 :
    Real → Nat → Real :=
  fun (K : Real) ↦ ec76064_3062_1_341 K

omit [Fintype I] in
theorem ec76064_3062_1_354 :
    @Eq.{1} Real (@ec76064_3062_1_31 (@ec76064_3062_1_63 ec76064_3062_1_162 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8)))) (@ec76064_3062_1_31 (@ec76064_3062_1_63 ec76064_3062_1_162 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8)))) :=
  @Eq.refl.{1} Real (@ec76064_3062_1_31 (@ec76064_3062_1_63 ec76064_3062_1_162 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8))))

omit [Fintype I] in
theorem ec76064_3062_1_355 :
    @Eq.{1} (Real → Real → Real) ec76064_3062_1_308 ec76064_3062_1_308 :=
  ec76064_3062_1_79 ec76064_3062_1_308

omit [Fintype I] in
theorem ec76064_3062_1_357 :
    @Eq.{1} (Real → Real → Real) ec76064_3062_1_311 ec76064_3062_1_311 :=
  ec76064_3062_1_79 ec76064_3062_1_311

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_359 :
    Real → Real → Real :=
  @ec76064_3062_1_68 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec76064_3062_1_133))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_360 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_299 K ec76064_3062_1_104

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_363 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_299 K ec76064_3062_1_92

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_364 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_299 K ec76064_3062_1_94

omit [Fintype I] in
theorem ec76064_3062_1_366 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec76064_3062_1_311 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec76064_3062_1_15)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76064_3062_1_15))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76064_3062_1_15))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76064_3062_1_15))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec76064_3062_1_15))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec76064_3062_1_15 ec76064_3062_1_311

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_373 :
    Real :=
  @ec76064_3062_1_2 (@ec76064_3062_1_12 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec76064_3062_1_112 ec76064_3062_1_129))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_376 :
    Real :=
  @ec76064_3062_1_31 (@ec76064_3062_1_63 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec76064_3062_1_104)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_384 :
    Real → Real :=
  fun (K : Real) ↦ @ec76064_3062_1_72 (@ec76064_3062_1_50 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real Real.instMonoidWithZero)))) K ec76064_3062_1_94

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_386 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec76064_3062_1_133))))))

omit [Fintype I] in
theorem ec76064_3062_1_388 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec76064_3062_1_308 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec76064_3062_1_133))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_3062_1_133 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_3062_1_133 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_3062_1_133 (ec76064_3062_1_308 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec76064_3062_1_133 ec76064_3062_1_308

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_390 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_342 m ec76064_3062_1_95

omit [Fintype I] in
theorem ec76064_3062_1_396 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_3062_1_99 ec76064_3062_1_131 (nat_lit 0) :=
  @ec76064_3062_1_145 ec76064_3062_1_131 (nat_lit 0) ec76064_3062_1_153

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_397 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_44 (ec76064_3062_1_360 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_400 :
    Real :=
  ec76064_3062_1_44 ec76064_3062_1_373

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_402 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_322 K ec76064_3062_1_131

omit [Fintype I] in
theorem ec76064_3062_1_403 :
    ∀ {b : Real} {a' b' : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))) ec76064_3062_1_131 a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))) b b' → @Eq.{1} Bool (Nat.ble b' a') Bool.false → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) ec76064_3062_1_131 b :=
  @Mathlib.Meta.NormNum.isNat_lt_true.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing ec76064_3062_1_244 ec76064_3062_1_131

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_405 :
    Real → Real :=
  ec76064_3062_1_308 ec76064_3062_1_226

omit [Fintype I] in
theorem ec76064_3062_1_407 :
    @Eq.{1} (Real → Real) ec76064_3062_1_386 ec76064_3062_1_386 :=
  @Eq.refl.{1} (Real → Real) ec76064_3062_1_386

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_408 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_322 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) ec76064_3062_1_131

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_412 :
    Decidable (Not (@Eq.{1} Nat ec76064_3062_1_95 ec76064_3062_1_82)) :=
  @instDecidableNot (@Eq.{1} Nat ec76064_3062_1_95 ec76064_3062_1_82) (instDecidableEqNat ec76064_3062_1_95 ec76064_3062_1_82)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_414 :
    Decidable (Not (@Eq.{1} Nat ec76064_3062_1_102 ec76064_3062_1_82)) :=
  @instDecidableNot (@Eq.{1} Nat ec76064_3062_1_102 ec76064_3062_1_82) (instDecidableEqNat ec76064_3062_1_102 ec76064_3062_1_82)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_419 :
    Real → Real :=
  ec76064_3062_1_308 ec76064_3062_1_270

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_424 :
    Real → Real :=
  ec76064_3062_1_308 ec76064_3062_1_271

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_425 :
    Real → Real :=
  ec76064_3062_1_308 ec76064_3062_1_283

omit [Fintype I] in
theorem ec76064_3062_1_428 :
    ∀ (K : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_3062_1_270 ec76064_3062_1_227) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) K e) ec76064_3062_1_270) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) K e) ec76064_3062_1_227)) (nat_lit 0) :=
  fun (K : Real) ↦ @ec76064_3062_1_49 ec76064_3062_1_270 ec76064_3062_1_227 K

omit [Fintype I] in
theorem ec76064_3062_1_437 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec76064_3062_1_270 ec76064_3062_1_270 → @Eq.{1} Prop (f ec76064_3062_1_270) (f ec76064_3062_1_270) :=
  @ec76064_3062_1_23 ec76064_3062_1_270 ec76064_3062_1_270

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_438 :
    Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))) ec76064_3062_1_317

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_444 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_150 ec76064_3062_1_373 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)

omit [Fintype I] in
theorem ec76064_3062_1_447 :
    ∀ {a : Real} {a' b : Int}, @Eq.{1} (Real → Real) ec76064_3062_1_386 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec76064_3062_1_133))))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_3062_1_133 a a' → @Eq.{1} Int (Int.neg a') b → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_3062_1_133 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec76064_3062_1_133)))))) a) b :=
  @Mathlib.Meta.NormNum.isInt_neg.{0} Real ec76064_3062_1_133 ec76064_3062_1_386

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_454 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_203 m (ec76064_3062_1_397 K)

omit [Fintype I] in
theorem ec76064_3062_1_458 :
    @Eq.{1} Real ec76064_3062_1_131 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @ec76064_3062_1_17 ec76064_3062_1_131 ec76064_3062_1_396

omit [Fintype I] in
theorem ec76064_3062_1_472 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_3062_1_133 ec76064_3062_1_271 (Int.ofNat (nat_lit 2)) :=
  @ec76064_3062_1_179 ec76064_3062_1_271 (nat_lit 2) ec76064_3062_1_285

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_474 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_221 ec76064_3062_1_123 (ec76064_3062_1_360 K)

omit [Fintype I] in
theorem ec76064_3062_1_476 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_3062_1_133 ec76064_3062_1_270 (Int.ofNat (nat_lit 1)) :=
  @ec76064_3062_1_179 ec76064_3062_1_270 (nat_lit 1) ec76064_3062_1_280

omit [Fintype I] in
theorem ec76064_3062_1_478 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_3062_1_133 ec76064_3062_1_283 (Int.ofNat (nat_lit 10)) :=
  @ec76064_3062_1_179 ec76064_3062_1_283 (nat_lit 10) (ec76064_3062_1_247 (nat_lit 10))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_481 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_150 ec76064_3062_1_123 (ec76064_3062_1_397 K)

omit [Fintype I] in
theorem ec76064_3062_1_482 :
    ∀ {a b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec76064_3062_1_140)))))) a → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec76064_3062_1_140)))))) b → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec76064_3062_1_140)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec76064_3062_1_140))) a b) :=
  @div_pos.{0} Real ec76064_3062_1_140 Real.partialOrder (@PosMulReflectLE.toPosMulReflectLT.{0} Real ec76064_3062_1_58 Real.partialOrder (@PosMulStrictMono.toPosMulReflectLE.{0} Real (@MulZeroClass.toMul.{0} Real ec76064_3062_1_58) ec76064_3062_1_118 Real.linearOrder ec76064_3062_1_85))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_486 :
    Real :=
  ec76064_3062_1_405 ec76064_3062_1_284

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_487 :
    Real :=
  ec76064_3062_1_308 ec76064_3062_1_227 ec76064_3062_1_284

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_490 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_322 ec76064_3062_1_376 K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_498 :
    Real :=
  ec76064_3062_1_425 ec76064_3062_1_284

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_501 :
    Real :=
  ec76064_3062_1_424 ec76064_3062_1_284

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_503 :
    Real :=
  ec76064_3062_1_419 ec76064_3062_1_284

omit [Fintype I] in
theorem ec76064_3062_1_505 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_3062_1_486 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) ec76064_3062_1_486 :=
  ec76064_3062_1_24 ec76064_3062_1_486

omit [Fintype I] in
theorem ec76064_3062_1_512 :
    @Eq.{1} Real ec76064_3062_1_270 ec76064_3062_1_270 :=
  @Eq.symm.{1} Real ec76064_3062_1_270 ec76064_3062_1_270 ec76064_3062_1_318

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_519 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_150 (ec76064_3062_1_481 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_522 :
    Real :=
  @ec76064_3062_1_31 (@ec76064_3062_1_63 ec76064_3062_1_186 (@Nat.instAtLeastTwoHAddOfNat (ec76064_3062_1_165 (nat_lit 8) ec76064_3062_1_112) (@instNeZeroNatHAdd_1 (nat_lit 8) ec76064_3062_1_112 ec76064_3062_1_129)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_526 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_311 (ec76064_3062_1_353 K ec76064_3062_1_274)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_529 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_311 (ec76064_3062_1_353 K ec76064_3062_1_275)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_531 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_150 (ec76064_3062_1_474 K) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_532 :
    Real :=
  @ec76064_3062_1_2 (@ec76064_3062_1_12 ec76064_3062_1_186 (@Nat.instAtLeastTwoHAddOfNat (ec76064_3062_1_165 (nat_lit 0) ec76064_3062_1_112) (@instNeZeroNatHAdd_1 (nat_lit 0) ec76064_3062_1_112 ec76064_3062_1_129)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_533 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_311 (ec76064_3062_1_341 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) ec76064_3062_1_274)

omit [Fintype I] in
theorem ec76064_3062_1_540 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_3062_1_99 ec76064_3062_1_373 (nat_lit 2) :=
  @ec76064_3062_1_145 ec76064_3062_1_373 (nat_lit 2) ec76064_3062_1_352

omit [Fintype I] in
theorem ec76064_3062_1_541 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_3062_1_99 ec76064_3062_1_376 (nat_lit 10) :=
  @ec76064_3062_1_145 ec76064_3062_1_376 (nat_lit 10) ec76064_3062_1_354

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_551 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec76064_3062_1_150 (ec76064_3062_1_390 m) (ec76064_3062_1_347 m p)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_559 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_322 ec76064_3062_1_279 (ec76064_3062_1_384 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_586 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_526 K ec76064_3062_1_227

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_589 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_529 K ec76064_3062_1_227

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_594 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_533 m ec76064_3062_1_231

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_596 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_526 K ec76064_3062_1_270

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_597 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_529 K ec76064_3062_1_270

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_598 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_533 m ec76064_3062_1_271

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_602 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_533 m ec76064_3062_1_270

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_610 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_293 ec76064_3062_1_373 (ec76064_3062_1_408 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_621 :
    Real → Real → Prop :=
  fun (K : Real) ↦ @Eq.{1} Real (ec76064_3062_1_596 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_629 :
    Real → Real → Prop :=
  fun (K : Real) ↦ @Eq.{1} Real (ec76064_3062_1_597 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_637 :
    Nat → Real → Prop :=
  fun (m : Nat) ↦ @Eq.{1} Real (ec76064_3062_1_602 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_662 :
    Real :=
  ec76064_3062_1_293 ec76064_3062_1_376 ec76064_3062_1_438

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_671 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_322 (ec76064_3062_1_364 K) (ec76064_3062_1_444 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_684 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ @ec76064_3062_1_65 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec76064_3062_1_140))) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_551 m p)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_689 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_308 (ec76064_3062_1_594 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_701 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_221 (ec76064_3062_1_531 m K) ec76064_3062_1_373

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_704 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_150 (ec76064_3062_1_531 m K) ec76064_3062_1_400

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_715 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_251 ec76064_3062_1_532 (ec76064_3062_1_408 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_720 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_308 (ec76064_3062_1_589 K) ec76064_3062_1_284

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_722 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_308 (ec76064_3062_1_586 K) ec76064_3062_1_284

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_726 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_308 (ec76064_3062_1_597 K) ec76064_3062_1_284

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_727 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_308 (ec76064_3062_1_596 K) ec76064_3062_1_284

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_728 :
    Real :=
  ec76064_3062_1_251 ec76064_3062_1_522 ec76064_3062_1_438

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_730 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_308 (ec76064_3062_1_602 m) ec76064_3062_1_284

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_731 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_3062_1_308 (ec76064_3062_1_598 m) ec76064_3062_1_284

omit [Fintype I] in
theorem ec76064_3062_1_734 :
    ∀ (K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_3062_1_726 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec76064_3062_1_726 K) :=
  fun (K : Real) ↦ ec76064_3062_1_24 (ec76064_3062_1_726 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_735 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_519 K (ec76064_3062_1_531 m K)

omit [Fintype I] in
theorem ec76064_3062_1_736 :
    ∀ (m : Nat), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_3062_1_731 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec76064_3062_1_731 m) :=
  fun (m : Nat) ↦ ec76064_3062_1_24 (ec76064_3062_1_731 m)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_757 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_405 (ec76064_3062_1_727 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_758 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_425 (ec76064_3062_1_722 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_778 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_150 (ec76064_3062_1_701 m K) (ec76064_3062_1_474 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_781 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_262 ec76064_3062_1_728 (ec76064_3062_1_402 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_819 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_689 m (ec76064_3062_1_726 K)

omit [Fintype I] in
theorem ec76064_3062_1_821 :
    @Eq.{1} Real (ec76064_3062_1_386 ec76064_3062_1_270) (@Int.rawCast.{0} Real ec76064_3062_1_133 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec76064_3062_1_386 ec76064_3062_1_270) (Int.negOfNat (nat_lit 1)) ec76064_3062_1_133 (@ec76064_3062_1_447 ec76064_3062_1_270 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec76064_3062_1_407 ec76064_3062_1_476 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_825 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_262 (ec76064_3062_1_715 m) (ec76064_3062_1_671 m K)

omit [Fintype I] in
theorem ec76064_3062_1_831 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec76064_3062_1_133)) (ec76064_3062_1_419 ec76064_3062_1_227) (nat_lit 0) :=
  @ec76064_3062_1_174 (ec76064_3062_1_419 ec76064_3062_1_227) (nat_lit 0) (@ec76064_3062_1_388 ec76064_3062_1_270 ec76064_3062_1_227 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec76064_3062_1_355 ec76064_3062_1_476 ec76064_3062_1_225 ec76064_3062_1_67)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_833 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_3062_1_262 (ec76064_3062_1_781 K) (ec76064_3062_1_490 K)

omit [Fintype I] in
theorem ec76064_3062_1_852 :
    ∀ (K : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) K ec76064_3062_1_275) ec76064_3062_1_270) ec76064_3062_1_270) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) K ec76064_3062_1_275) ec76064_3062_1_270) :=
  fun (K : Real) ↦ @Mathlib.Tactic.Ring.Common.mul_pf_left.{0} Real Real.instCommSemiring ec76064_3062_1_270 ec76064_3062_1_270 ec76064_3062_1_270 K ec76064_3062_1_275 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec76064_3062_1_311 ec76064_3062_1_270 ec76064_3062_1_270) (nat_lit 1) ec76064_3062_1_188 (@ec76064_3062_1_366 ec76064_3062_1_270 ec76064_3062_1_270 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec76064_3062_1_357 ec76064_3062_1_280 ec76064_3062_1_280 (@Eq.refl.{1} Nat (nat_lit 1))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_862 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_262 (ec76064_3062_1_825 m K) (ec76064_3062_1_559 K)

omit [Fintype I] in
theorem ec76064_3062_1_940 :
    ∀ (K : Real), @Eq.{1} Real K (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_3062_1_596 K) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (K : Real) ↦ @ec76064_3062_1_54 (ec76064_3062_1_596 K) K ec76064_3062_1_274 ec76064_3062_1_320 (@Eq.mpr.{0} (ec76064_3062_1_621 K (ec76064_3062_1_596 K)) (ec76064_3062_1_621 K (ec76064_3062_1_596 K)) (@id.{0} (@Eq.{1} Prop (ec76064_3062_1_621 K (ec76064_3062_1_596 K)) (ec76064_3062_1_621 K (ec76064_3062_1_596 K))) (ec76064_3062_1_437 (fun (_a : Real) ↦ ec76064_3062_1_621 K (ec76064_3062_1_526 K _a)) ec76064_3062_1_512)) (@Eq.refl.{1} Real (ec76064_3062_1_596 K)))

omit [Fintype I] in
theorem ec76064_3062_1_942 :
    ∀ (m : Nat), @Eq.{1} Real (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_3062_1_602 m) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (m : Nat) ↦ @ec76064_3062_1_54 (ec76064_3062_1_602 m) (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) ec76064_3062_1_274 ec76064_3062_1_320 (@Eq.mpr.{0} (ec76064_3062_1_637 m (ec76064_3062_1_602 m)) (ec76064_3062_1_637 m (ec76064_3062_1_602 m)) (@id.{0} (@Eq.{1} Prop (ec76064_3062_1_637 m (ec76064_3062_1_602 m)) (ec76064_3062_1_637 m (ec76064_3062_1_602 m))) (ec76064_3062_1_437 (fun (_a : Real) ↦ ec76064_3062_1_637 m (ec76064_3062_1_533 m _a)) ec76064_3062_1_512)) (@Eq.refl.{1} Real (ec76064_3062_1_602 m)))

omit [Fintype I] in
theorem ec76064_3062_1_962 :
    ∀ (m : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_3062_1_271 ec76064_3062_1_284) (ec76064_3062_1_730 m)) (ec76064_3062_1_731 m) :=
  fun (m : Nat) ↦ @ec76064_3062_1_39 ec76064_3062_1_271 ec76064_3062_1_284 (ec76064_3062_1_730 m) (ec76064_3062_1_731 m) ec76064_3062_1_284 (ec76064_3062_1_731 m) (@ec76064_3062_1_26 ec76064_3062_1_271 (ec76064_3062_1_602 m) ec76064_3062_1_284 (ec76064_3062_1_598 m) ec76064_3062_1_284 (ec76064_3062_1_731 m) (@Mathlib.Tactic.Ring.Common.mul_pf_right.{0} Real Real.instCommSemiring ec76064_3062_1_271 ec76064_3062_1_270 ec76064_3062_1_271 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) ec76064_3062_1_274 (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec76064_3062_1_311 ec76064_3062_1_271 ec76064_3062_1_270) (nat_lit 2) ec76064_3062_1_188 (@ec76064_3062_1_366 ec76064_3062_1_271 ec76064_3062_1_270 (nat_lit 2) (nat_lit 1) (nat_lit 2) ec76064_3062_1_357 ec76064_3062_1_285 ec76064_3062_1_280 (@Eq.refl.{1} Nat (nat_lit 2))))) (ec76064_3062_1_7 ec76064_3062_1_271) (ec76064_3062_1_736 m)) (ec76064_3062_1_22 (ec76064_3062_1_730 m)) (ec76064_3062_1_736 m)

omit [Fintype I] in
theorem ec76064_3062_1_979 :
    ∀ (K : Real), @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) K ec76064_3062_1_94) (ec76064_3062_1_726 K) :=
  fun (K : Real) ↦ @Mathlib.Tactic.Ring.Common.pow_congr.{0} Real Real.instCommSemiring K (ec76064_3062_1_727 K) (ec76064_3062_1_726 K) ec76064_3062_1_94 (@ec76064_3062_1_80 (@instHAdd.{0} Nat (@Distrib.toAdd.{0} Nat ec76064_3062_1_89)) ec76064_3062_1_275 (@ec76064_3062_1_4 (@Zero.toOfNat0.{0} Nat (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat ec76064_3062_1_5))))) (ec76064_3062_1_940 K) (@Mathlib.Tactic.Ring.cast_pos.{0} Nat Nat.instCommSemiring ec76064_3062_1_94 (nat_lit 20) (@Mathlib.Meta.NormNum.isNat_ofNat.{0} Nat Nat.instAddMonoidWithOne ec76064_3062_1_94 (nat_lit 20) (@Eq.refl.{1} Nat ec76064_3062_1_94))) (@Mathlib.Tactic.Ring.Common.pow_add.{0} Real Real.instCommSemiring (ec76064_3062_1_727 K) (ec76064_3062_1_726 K) ec76064_3062_1_503 ec76064_3062_1_275 ec76064_3062_1_82 (ec76064_3062_1_726 K) (@Mathlib.Tactic.Ring.Common.single_pow.{0} Real Real.instCommSemiring (ec76064_3062_1_596 K) (ec76064_3062_1_597 K) ec76064_3062_1_275 (@Mathlib.Tactic.Ring.Common.mul_pow_mul.{0} Real Real.instCommSemiring ec76064_3062_1_270 ec76064_3062_1_270 ec76064_3062_1_274 ec76064_3062_1_275 ec76064_3062_1_275 K (ec76064_3062_1_597 K) (ec76064_3062_1_597 K) (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Nat (ec76064_3062_1_312 ec76064_3062_1_274 ec76064_3062_1_275) (nat_lit 20) ec76064_3062_1_193 (@Mathlib.Meta.NormNum.isNat_mul.{0} Nat ec76064_3062_1_5 ec76064_3062_1_312 ec76064_3062_1_274 ec76064_3062_1_275 (nat_lit 1) (nat_lit 20) (nat_lit 20) (@Eq.refl.{1} (Nat → Nat → Nat) ec76064_3062_1_312) (ec76064_3062_1_246 (nat_lit 1)) (ec76064_3062_1_246 (nat_lit 20)) (@Eq.refl.{1} Nat (nat_lit 20)))) (@Mathlib.Tactic.Ring.Common.one_pow.{0} Real Real.instCommSemiring ec76064_3062_1_270 ec76064_3062_1_275 (@Mathlib.Meta.NormNum.IsNat.mk.{0} Real ec76064_3062_1_188 ec76064_3062_1_270 ec76064_3062_1_112 ec76064_3062_1_318)) (@Eq.mpr.{0} (ec76064_3062_1_629 K (ec76064_3062_1_597 K)) (ec76064_3062_1_629 K (ec76064_3062_1_597 K)) (@id.{0} (@Eq.{1} Prop (ec76064_3062_1_629 K (ec76064_3062_1_597 K)) (ec76064_3062_1_629 K (ec76064_3062_1_597 K))) (ec76064_3062_1_437 (fun (_a : Real) ↦ ec76064_3062_1_629 K (ec76064_3062_1_529 K _a)) ec76064_3062_1_512)) (@Eq.refl.{1} Real (ec76064_3062_1_597 K))) (ec76064_3062_1_852 K))) (@Mathlib.Tactic.Ring.Common.pow_zero.{0} Real Real.instCommSemiring (ec76064_3062_1_727 K) ec76064_3062_1_270 ec76064_3062_1_318) (@ec76064_3062_1_39 (ec76064_3062_1_597 K) ec76064_3062_1_284 ec76064_3062_1_503 (ec76064_3062_1_726 K) ec76064_3062_1_284 (ec76064_3062_1_726 K) (@ec76064_3062_1_26 (ec76064_3062_1_597 K) ec76064_3062_1_270 ec76064_3062_1_284 (ec76064_3062_1_597 K) ec76064_3062_1_284 (ec76064_3062_1_726 K) (ec76064_3062_1_852 K) (ec76064_3062_1_7 (ec76064_3062_1_597 K)) (ec76064_3062_1_734 K)) (ec76064_3062_1_22 ec76064_3062_1_503) (ec76064_3062_1_734 K)))

omit [Fintype I] in
theorem ec76064_3062_1_996 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_3062_1_731 m) (ec76064_3062_1_819 m K)) (ec76064_3062_1_726 K) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_3062_1_715 m) (ec76064_3062_1_671 m K)) (ec76064_3062_1_726 K) :=
  fun (m : Nat) (K : Real) ↦ @ec76064_3062_1_19 (ec76064_3062_1_715 m) (ec76064_3062_1_731 m) (ec76064_3062_1_671 m K) (ec76064_3062_1_819 m K) (ec76064_3062_1_726 K) (@ec76064_3062_1_9 ec76064_3062_1_532 ec76064_3062_1_501 (ec76064_3062_1_408 m) (ec76064_3062_1_730 m) (ec76064_3062_1_731 m) (@ec76064_3062_1_33 ec76064_3062_1_532 (nat_lit 2) (@ec76064_3062_1_145 ec76064_3062_1_532 (nat_lit 2) ec76064_3062_1_352)) (@ec76064_3062_1_14 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_730 m) ec76064_3062_1_131 ec76064_3062_1_284 (ec76064_3062_1_730 m) (ec76064_3062_1_942 m) ec76064_3062_1_458 (@ec76064_3062_1_41 (ec76064_3062_1_730 m) ec76064_3062_1_284 ec76064_3062_1_284 (ec76064_3062_1_730 m) ec76064_3062_1_42 (ec76064_3062_1_24 (ec76064_3062_1_730 m)))) (ec76064_3062_1_962 m)) (@ec76064_3062_1_14 (ec76064_3062_1_364 K) (ec76064_3062_1_726 K) (ec76064_3062_1_444 m) (ec76064_3062_1_731 m) (ec76064_3062_1_819 m K) (ec76064_3062_1_979 K) (@ec76064_3062_1_9 ec76064_3062_1_373 ec76064_3062_1_501 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) (ec76064_3062_1_730 m) (ec76064_3062_1_731 m) (@ec76064_3062_1_33 ec76064_3062_1_373 (nat_lit 2) ec76064_3062_1_540) (ec76064_3062_1_942 m) (ec76064_3062_1_962 m)) (@ec76064_3062_1_41 (ec76064_3062_1_726 K) (ec76064_3062_1_731 m) (ec76064_3062_1_689 m ec76064_3062_1_284) (ec76064_3062_1_819 m K) (@ec76064_3062_1_60 (ec76064_3062_1_598 m) ec76064_3062_1_284 (ec76064_3062_1_594 m) ec76064_3062_1_284 (@ec76064_3062_1_3 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) ec76064_3062_1_274 ec76064_3062_1_271 ec76064_3062_1_231 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec76064_3062_1_386 ec76064_3062_1_271) (Int.negOfNat (nat_lit 2)) ec76064_3062_1_133 (@ec76064_3062_1_447 ec76064_3062_1_271 (Int.ofNat (nat_lit 2)) (Int.negOfNat (nat_lit 2)) ec76064_3062_1_407 ec76064_3062_1_472 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 2)))))) ec76064_3062_1_42) (@Mathlib.Tactic.Ring.Common.add_pf_add_gt.{0} Real Real.instCommSemiring (ec76064_3062_1_726 K) ec76064_3062_1_284 (ec76064_3062_1_726 K) (ec76064_3062_1_594 m) (ec76064_3062_1_734 K))))

omit [Fintype I] in
theorem ec76064_3062_1_1002 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_3062_1_715 m) (ec76064_3062_1_671 m K)) (ec76064_3062_1_726 K) :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_996 m K (@ec76064_3062_1_6 (ec76064_3062_1_598 m) ec76064_3062_1_284 (ec76064_3062_1_594 m) (ec76064_3062_1_726 K) (ec76064_3062_1_726 K) (@ec76064_3062_1_49 ec76064_3062_1_271 ec76064_3062_1_231 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.oddH m) ec76064_3062_1_274 (@ec76064_3062_1_174 (ec76064_3062_1_424 ec76064_3062_1_231) (nat_lit 0) (@ec76064_3062_1_388 ec76064_3062_1_271 ec76064_3062_1_231 (Int.ofNat (nat_lit 2)) (Int.negOfNat (nat_lit 2)) (Int.ofNat (nat_lit 0)) ec76064_3062_1_355 ec76064_3062_1_472 (ec76064_3062_1_170 (Int.negOfNat (nat_lit 2))) ec76064_3062_1_67))) (ec76064_3062_1_30 (ec76064_3062_1_726 K)))

omit [Fintype I] in
theorem ec76064_3062_1_1006 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_559 K) (ec76064_3062_1_720 K) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_3062_1_726 K) (ec76064_3062_1_720 K)) ec76064_3062_1_284 → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_3062_1_825 m K) (ec76064_3062_1_559 K)) ec76064_3062_1_284 :=
  fun (m : Nat) (K : Real) ↦ @ec76064_3062_1_19 (ec76064_3062_1_825 m K) (ec76064_3062_1_726 K) (ec76064_3062_1_559 K) (ec76064_3062_1_720 K) ec76064_3062_1_284 (ec76064_3062_1_1002 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1055 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_3062_1_726 K) (ec76064_3062_1_720 K)) ec76064_3062_1_284 → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_3062_1_825 m K) (ec76064_3062_1_559 K)) ec76064_3062_1_284 :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1006 m K (@ec76064_3062_1_14 ec76064_3062_1_279 ec76064_3062_1_284 (ec76064_3062_1_384 K) (ec76064_3062_1_726 K) (ec76064_3062_1_720 K) (@ec76064_3062_1_17 ec76064_3062_1_279 (@ec76064_3062_1_145 ec76064_3062_1_279 (nat_lit 0) ec76064_3062_1_153)) (ec76064_3062_1_979 K) (@ec76064_3062_1_41 ec76064_3062_1_284 (ec76064_3062_1_726 K) (ec76064_3062_1_720 K) (ec76064_3062_1_720 K) (@ec76064_3062_1_60 (ec76064_3062_1_597 K) ec76064_3062_1_284 (ec76064_3062_1_589 K) ec76064_3062_1_284 (@ec76064_3062_1_77 K ec76064_3062_1_275 ec76064_3062_1_270 ec76064_3062_1_227 ec76064_3062_1_821) ec76064_3062_1_42) (ec76064_3062_1_30 (ec76064_3062_1_720 K))))

omit [Fintype I] in
theorem ec76064_3062_1_1058 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec76064_3062_1_825 m K) (ec76064_3062_1_559 K)) ec76064_3062_1_284 :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1055 m K (@ec76064_3062_1_6 (ec76064_3062_1_597 K) ec76064_3062_1_284 (ec76064_3062_1_589 K) ec76064_3062_1_284 ec76064_3062_1_284 (ec76064_3062_1_428 K ec76064_3062_1_275 ec76064_3062_1_831) ec76064_3062_1_338)

omit [Fintype I] in
theorem ec76064_3062_1_1068 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real ec76064_3062_1_131 ec76064_3062_1_284 → @Eq.{1} Real (ec76064_3062_1_862 m K) ec76064_3062_1_131 :=
  fun (m : Nat) (K : Real) ↦ @Mathlib.Tactic.Ring.of_eq.{1} Real (ec76064_3062_1_862 m K) ec76064_3062_1_131 ec76064_3062_1_284 (ec76064_3062_1_1058 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1069 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Real (ec76064_3062_1_862 m K) ec76064_3062_1_131 :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_1068 m K ec76064_3062_1_458

omit [Fintype I] in
theorem ec76064_3062_1_1073 :
    ∀ (m : Nat) (K : Real), @Eq.{1} Prop (ec76064_3062_1_159 (ec76064_3062_1_862 m K) ec76064_3062_1_229) (ec76064_3062_1_159 ec76064_3062_1_131 ec76064_3062_1_229) :=
  fun (m : Nat) (K : Real) ↦ @ec76064_3062_1_23 (ec76064_3062_1_862 m K) ec76064_3062_1_131 (fun (_a : Real) ↦ ec76064_3062_1_159 _a ec76064_3062_1_229) (ec76064_3062_1_1069 m K)

omit [Fintype I] in
theorem ec76064_3062_1_1074 :
    ∀ (m : Nat) (K : Real), ec76064_3062_1_159 (ec76064_3062_1_862 m K) ec76064_3062_1_229 → ec76064_3062_1_296 ec76064_3062_1_229 :=
  fun (m : Nat) (K : Real) ↦ @Eq.mp.{0} (ec76064_3062_1_159 (ec76064_3062_1_862 m K) ec76064_3062_1_229) (ec76064_3062_1_296 ec76064_3062_1_229) (ec76064_3062_1_1073 m K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_1156 :
    Nat → Real → Real :=
  fun (m : Nat) (K : Real) ↦ ec76064_3062_1_671 m K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_2 :
    [self : OfNat.{0} Real (nat_lit 2)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_6 :
    [NatCast.{0} Real] → [Nat.AtLeastTwo (nat_lit 2)] → OfNat.{0} Real (nat_lit 2) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 2)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_10 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_12 :
    [self : OfNat.{0} Real (nat_lit 10)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_20 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_29 :
    [NatCast.{0} Real] → [Nat.AtLeastTwo (nat_lit 10)] → OfNat.{0} Real (nat_lit 10) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 10)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_32 :
    Nat → Real :=
  fun (p : Nat) ↦ ec76064_4235_1_10 p

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_34 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_4235_1_10 L

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_40 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_4235_1_10 m

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_41 :
    [Nat.AtLeastTwo (nat_lit 2)] → OfNat.{0} Real (nat_lit 2) :=
  @ec76064_4235_1_6 Real.instNatCast

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_42 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_20 K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_43 :
    Nat → Real :=
  fun (L : Nat) ↦ ec76064_4235_1_10 (OAI.NumberTheory.Vojta.Geometry.Jacobian.Count.reserve L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_44 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_48 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_50 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_55 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_58 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_61 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_68 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_72 :
    Nat → Bool :=
  Nat.ble ec76064_4235_1_58

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_87 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_95 :
    Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_117 :
    Nat → Real → Real :=
  fun (L : Nat) ↦ ec76064_4235_1_87 (ec76064_4235_1_34 L)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_120 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_121 :
    Nat → Real → Real :=
  fun (L : Nat) (H : Real) ↦ ec76064_4235_1_117 L H

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_123 :
    Real → Real :=
  ec76064_4235_1_87 ec76064_4235_1_68

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_128 :
    Real → Nat → Real :=
  fun (K : Real) ↦ ec76064_4235_1_120 K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_131 :
    Real → Real :=
  ec76064_4235_1_95 ec76064_4235_1_68

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_137 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_131 K

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_140 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec76064_4235_1_120 (ec76064_4235_1_32 p) m

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_141 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_123 (ec76064_4235_1_42 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_144 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_128 K ec76064_4235_1_55

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_145 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_128 K ec76064_4235_1_44

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_147 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_128 K ec76064_4235_1_61

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_148 :
    Real → Real :=
  fun (B : Real) ↦ ec76064_4235_1_120 B ec76064_4235_1_55

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_149 :
    Real :=
  @ec76064_4235_1_12 (@ec76064_4235_1_29 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec76064_4235_1_55)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_152 :
    Real → Real :=
  fun (B : Real) ↦ Real.exp (ec76064_4235_1_148 B)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_154 :
    Real :=
  @ec76064_4235_1_2 (@ec76064_4235_1_41 (@Nat.instAtLeastTwoHAddOfNat ec76064_4235_1_58 (@Nat.instNeZeroSucc ec76064_4235_1_48)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_176 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_20 (ec76064_4235_1_144 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_179 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_20 (ec76064_4235_1_145 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_183 :
    Nat → Real :=
  fun (m : Nat) ↦ ec76064_4235_1_120 (ec76064_4235_1_40 m) ec76064_4235_1_50

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_246 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_131 (ec76064_4235_1_145 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_249 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_131 (ec76064_4235_1_144 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_251 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_123 (ec76064_4235_1_176 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_252 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_123 (ec76064_4235_1_179 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_263 :
    Real → Real :=
  fun (K : Real) ↦ ec76064_4235_1_20 (ec76064_4235_1_246 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_308 :
    Nat → Real → Real :=
  fun (L : Nat) (K : Real) ↦ ec76064_4235_1_117 L (ec76064_4235_1_246 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_311 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec76064_4235_1_87 (ec76064_4235_1_183 m) (ec76064_4235_1_140 m p)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_332 :
    Nat → Real → Real → Real :=
  fun (L : Nat) (H K : Real) ↦ ec76064_4235_1_95 (ec76064_4235_1_121 L H) (ec76064_4235_1_246 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_333 :
    Nat → Real → Real → Real :=
  fun (L : Nat) (H K : Real) ↦ ec76064_4235_1_87 (ec76064_4235_1_121 L H) (ec76064_4235_1_263 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_404 :
    Nat → Real → Real → Real :=
  fun (L : Nat) (H K : Real) ↦ ec76064_4235_1_87 (ec76064_4235_1_332 L H K) (ec76064_4235_1_249 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_405 :
    Nat → Real → Real → Real :=
  fun (L : Nat) (H K : Real) ↦ Real.exp (ec76064_4235_1_404 L H K)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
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

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count
open MvPolynomial Filter Real

@[reducible] noncomputable def ec70422_944_1_7 :
    Real → Real :=
  fun (x : Real) ↦ Real.exp (Real.exp x)

@[reducible] noncomputable def ec70422_944_1_12 :
    Real → Real :=
  fun (x : Real) ↦ Real.exp (ec70422_944_1_7 x)

@[reducible] noncomputable def ec70422_944_1_21 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))

@[reducible] noncomputable def ec70422_944_1_23 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec70422_944_1_86 :
    Real → Real :=
  fun (x : Real) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) x ec70422_944_1_21

@[reducible] noncomputable def ec70422_944_1_89 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec70422_944_1_91 :
    Real → Real :=
  fun (x : Real) ↦ Real.exp (ec70422_944_1_86 x)

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1279))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2969))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_7 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 767))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_21 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_26 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_27 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_28 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_30 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_38 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_55 :
    Real :=
  ec70422_1120_1_7 ec70422_1120_1_21

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_60 :
    Real :=
  ec70422_1120_1_7 ec70422_1120_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_77 :
    Real → Nat :=
  fun (n : Real) ↦ @Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_78 :
    Real → Real :=
  fun (n : Real) ↦ @Max.max.{0} Real Real.instMax n ec70422_1120_1_30

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_96 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_102 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1120_1_7 (ec70422_1120_1_77 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_118 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1120_1_96 n ec70422_1120_1_26

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_123 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec70422_1120_1_26)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_133 :
    Real → Nat :=
  fun (n : Real) ↦ @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (ec70422_1120_1_77 n) ec70422_1120_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_139 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1120_1_7 (ec70422_1120_1_133 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_174 :
    Real → Nat :=
  fun (n : Real) ↦ @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) (ec70422_1120_1_133 n) ec70422_1120_1_27

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_182 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1120_1_7 (ec70422_1120_1_174 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_186 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1120_1_96 (ec70422_1120_1_139 n) ec70422_1120_1_27

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_218 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1120_1_7 (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) ec70422_1120_1_21 (ec70422_1120_1_174 n))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1120_1_223 :
    Real → Real :=
  fun (n : Real) ↦ @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec70422_1120_1_55 (ec70422_1120_1_182 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_69 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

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

variable {I A : Type}
  [Fintype I]
  [DecidableEq I]
  [Fintype A]

section
variable {R : Type} [CommRing R]

omit [Fintype I] [DecidableEq I] in
lemma eval_congr {x x' : I → ℤ} (hx : ∀ i, (x i : R) = ↑(x' i))
    (p : MvPolynomial I ℤ) :
    (eval x p : R) = ↑(eval x' p) := by
  simp_rw [← OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.zEval, hx]

end

variable {n r : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1279))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_3 :
    ∀ {a b : Nat}, @LT.lt.{0} Nat (@Preorder.toLT.{0} Nat Nat.instPreorder) a b → @LE.le.{0} Nat (@Preorder.toLE.{0} Nat Nat.instPreorder) a b :=
  @LT.lt.le.{0} Nat Nat.instPreorder

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4249))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 849))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_12 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_13 :
    Pow.{0, 0} Int Nat → HPow.{0, 0, 0} Int Nat Int :=
  @instHPow.{0, 0} Int Nat

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_15 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_17 :
    OfNat.{0} Real (nat_lit 1) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_21 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 817))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_23 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_28 :
    ∀ (ℓ : Nat), Nat.Prime ℓ → @LT.lt.{0} Nat instLTNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) ℓ :=
  fun (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @Nat.Prime.one_lt ℓ hp

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_29 :
    ∀ {a₁ a₂ : Int} (f : Int → Prop), @Eq.{1} Int a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Int Prop

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_30 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_31 :
    CommSemiring.{0} Int :=
  @CommRing.toCommSemiring.{0} Int Int.instCommRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_32 :
    Semiring.{0} Int :=
  @CommSemiring.toSemiring.{0} Int Int.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_33 :
    Nat → Int :=
  @Nat.cast.{0} Int instNatCastInt

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_34 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_35 :
    ∀ {a₁ a₂ : Prop} (f : Prop → Prop), @Eq.{1} Prop a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Prop Prop

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_36 :
    ∀ (a b c : Int), @Eq.{1} Int (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int (@CommMagma.toMul.{0} Int (@CommSemigroup.toCommMagma.{0} Int Int.instCommSemigroup))) a (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int (@CommMagma.toMul.{0} Int (@CommSemigroup.toCommMagma.{0} Int Int.instCommSemigroup))) b c)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int (@CommMagma.toMul.{0} Int (@CommSemigroup.toCommMagma.{0} Int Int.instCommSemigroup))) b (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int (@CommMagma.toMul.{0} Int (@CommSemigroup.toCommMagma.{0} Int Int.instCommSemigroup))) a c)) :=
  @mul_left_comm.{0} Int Int.instCommSemigroup

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_37 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_38 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_40 :
    Int → Real :=
  @Int.cast.{0} Real Real.instIntCast

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_41 :
    Real → Real :=
  @abs.{0} Real Real.lattice Real.instAddGroup

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_43 :
    (I : Type) → (I → Int) → @RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)) :=
  fun (I : Type) ↦ @MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_45 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_47 :
    HPow.{0, 0, 0} Int Nat Int → Int → Nat → Int :=
  @HPow.hPow.{0, 0, 0} Int Nat Int

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_48 :
    Nat → Int :=
  fun (ℓ : Nat) ↦ ec23433_2402_1_33 ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_51 :
    Nat → Real :=
  fun (ℓ : Nat) ↦ ec23433_2402_1_23 ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_58 :
    NonAssocSemiring.{0} Int :=
  @Semiring.toNonAssocSemiring.{0} Int ec23433_2402_1_32

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_64 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_65 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real ec23433_2402_1_37

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_68 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_70 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_72 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_73 :
    @AddLeftMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_74 :
    Nat → Real :=
  fun (ℓ : Nat) ↦ Real.log (ec23433_2402_1_51 ℓ)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_76 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_78 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_83 :
    Real :=
  ec23433_2402_1_17 (@One.toOfNat1.{0} Real Real.instOne)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_92 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_93 :
    Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_100 :
    Int → Int → Int :=
  @HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_107 :
    Int → Int → Int :=
  @HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_119 :
    Real :=
  ec23433_2402_1_23 ec23433_2402_1_78

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_140 :
    Nat → Real :=
  @Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec23433_2402_1_65)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_159 :
    Nat → Int :=
  @Nat.cast.{0} Int (@AddMonoidWithOne.toNatCast.{0} Int (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Int (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Int (@Semiring.toNonAssocSemiring.{0} Int Int.instSemiring))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_161 :
    Nat → Real :=
  @Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_170 :
    @CharZero.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing)))) :=
  @FloorSemiring.instCharZero.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_184 :
    Real → Nat → Real :=
  ec23433_2402_1_45 (ec23433_2402_1_34 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_186 :
    Nat → Real :=
  fun (ℓ : Nat) ↦ ec23433_2402_1_161 ℓ

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_192 :
    Real → Nat → Real :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_93 (ec23433_2402_1_74 ℓ) r

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_222 :
    (I : Type) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat ec23433_2402_1_15) ec23433_2402_1_32) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat ec23433_2402_1_15) ec23433_2402_1_32 (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_235 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec23433_2402_1_78 (@Nat.instNeZeroSucc ec23433_2402_1_72)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_236 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_548 :
    (I : Type) → @RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec23433_2402_1_222 I) ec23433_2402_1_58 → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → Int :=
  fun (I : Type) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec23433_2402_1_222 I) ec23433_2402_1_58) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec23433_2402_1_222 I) ec23433_2402_1_58)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec23433_2402_1_575 :
    ∀ (ℓ : Nat), Nat.Prime ℓ → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (Real.log (ec23433_2402_1_51 ℓ)) :=
  fun (ℓ : Nat) (hp : Nat.Prime ℓ) ↦ @Real.log_nonneg (ec23433_2402_1_51 ℓ) (@Iff.mpr (@LE.le.{0} Real (@Preorder.toLE.{0} Real ec23433_2402_1_21) (ec23433_2402_1_17 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec23433_2402_1_65))) (ec23433_2402_1_140 ℓ)) (@LE.le.{0} Nat instLENat ec23433_2402_1_78 ℓ) (@Nat.one_le_cast.{0} Real ec23433_2402_1_65 Real.partialOrder ec23433_2402_1_73 Real.instZeroLEOneClass ec23433_2402_1_170 ℓ) (@ec23433_2402_1_3 ec23433_2402_1_78 ℓ (ec23433_2402_1_28 ℓ hp)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec23433_2402_1_1142 :
    Real → Nat → Real :=
  fun (r : Real) (ℓ : Nat) ↦ ec23433_2402_1_192 r ℓ

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_Padding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding masks by padded lists

At the target, multiply every mask on the left by the elements of the
padding list. At a helper, first take a small representative modulo
`ℓ^s`. This encoding preserves approximate matches. For a product of
masks the chosen representative may differ from the product of the two
representatives. The padding list supplies a transport between congruent
small representatives in both directions.
-/

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

variable {L : ℝ}

@[reducible] noncomputable def ec69537_1574_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


