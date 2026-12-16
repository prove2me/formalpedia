-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.goal_bound_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T17:18:37.400905+00:00
-- url     : https://prove2.me/submissions/95303285-ac76-41f4-b8c9-458401bb810d

import Lean
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Definitions.hex_3f.hex_54.Def_OAIQ846ER042
import Theorems.hex_c5.hex_30.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3038_q846
import Theorems.hex_b3.hex_17.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3393_q846
import Theorems.hex_f3.hex_e5.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3546_q846
import Theorems.hex_5f.hex_7e.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3553_q846
import Theorems.hex_d2.hex_04.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3554_q846
import Theorems.hex_51.hex_80.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3555_q846
import Theorems.hex_af.hex_f7.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3556_q846
import Theorems.hex_32.hex_99.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3557_q846
import Theorems.hex_c1.hex_4a.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3573_q846
import Theorems.hex_fc.hex_4d.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3588_q846
import Theorems.hex_32.hex_f0.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3589_q846
import Theorems.hex_13.hex_6a.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3590_q846
import Theorems.hex_cd.hex_b2.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3591_q846
import Theorems.hex_c6.hex_6d.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3592_q846
import Theorems.hex_89.hex_d4.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3594_q846
import Theorems.hex_25.hex_26.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3624_q846
import Theorems.hex_47.hex_86.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3630_q846
import Theorems.hex_09.hex_c5.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3631_q846
import Theorems.hex_04.hex_06.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3632_q846
import Theorems.hex_83.hex_89.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3633_q846
import Theorems.hex_95.hex_b5.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3634_q846
import Theorems.hex_cd.hex_1f.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3637_q846
import Theorems.hex_3c.hex_02.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3638_q846
import Theorems.hex_8f.hex_86.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3650_q846
import Theorems.hex_d4.hex_1a.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3651_q846
import Theorems.hex_d9.hex_6e.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3652_q846
import Theorems.hex_f4.hex_ae.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3653_q846
import Theorems.hex_de.hex_09.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3654_q846
import Theorems.hex_f2.hex_49.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3655_q846
import Theorems.hex_b6.hex_7f.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3656_q846
import Theorems.hex_22.hex_8a.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3657_q846
import Theorems.hex_0c.hex_16.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_ec64359_4088_1_3743_q846
import Theorems.hex_96.hex_02.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_zone_band_q846
import Theorems.hex_32.hex_24.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_zone_pos_q846
import Theorems.hex_07.hex_7d.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_zone_upper_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Psi
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Window.trims_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.mem_retained _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A curved PL profile

We approximate the quadratic `(1 - 3 q η)t + η t²` on `[1,q]` using a finite
maximum of its tangents, as a variant of chord interpolation in t:sat.
This gives the same curvature gap (tangent-line version of t:chordgap).
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

private theorem line_formula (a t : ℝ) :
    p.line a t = (1 - 3 * q * p.eta) * t + p.eta * (t ^ 2 - (t - a) ^ 2) := by
  unfold line slopeAt intercept
  ring

private theorem w0_small : p.w0 ≤ p.eta ∧ p.w0 ≤ 1 := by
  have hB : 1 ≤ p.B := le_trans (by norm_num) p.B_ge
  exact ⟨inv_anti₀ (by positivity)
      (pow_le_pow_right₀ hB (by decide)),
    inv_le_one_of_one_le₀ (one_le_pow₀ hB)⟩

-- Curvature gap. The nearest sample improves the value by more than ζ.
private theorem zeta_budget :
    p.zeta ≤ p.eta * (p.w0 ^ 2 - (p.w0 / 2) ^ 2) := by
  have hB := p.B_pos
  unfold zeta eta w0
  field_simp
  have : (2 : ℝ) ≤ p.B ^ 8 := by
    have h := p.B_ge
    exact le_trans (by linarith : (2 : ℝ) ≤ p.B)
      (le_self_pow₀ (by linarith) (by decide))
  linarith

private theorem gap {t a : ℝ} (ht : t ∈ Set.Icc 1 (q : ℝ)) (hd : p.w0 ≤ |t - a|) :
    p.line a t + p.zeta ≤ p.psi t := by
  obtain ⟨b, hb, hd'⟩ := p.samples_cover ht
  apply le_trans _ (p.line_le hb t)
  rw [line_formula, line_formula]
  have hη := p.eta_pos
  have h₁ := sq_le_sq.mpr (le_trans hd'.le (le_abs_self _))
  have h₂ := sq_le_sq.mpr (le_trans (abs_of_pos p.w0_pos).le hd)
  linear_combination p.zeta_budget + p.eta * h₁ + p.eta * h₂

theorem psi_cover : TangentCover p p.psi := by
  classical
  let s := p.samples.filter (· ∈ Set.Icc (1 + p.eta) (q - p.eta))
  let tan (a : s) : Tangent p p.psi :=
    have ha := (Finset.mem_filter.mp a.property).1
    { A := p.slopeAt a
      C := p.intercept a
      t0 := a
      t0_mem := (Finset.mem_filter.mp a.property).2
      A_mem := p.slope_mem ha
      C_nonpos := p.intercept_nonpos _
      support := fun t _ => p.line_le ha t
      gap := fun _ ht hd => p.gap ht hd }
  refine ⟨fun t ht => le_trans (p.psi_upper (by linarith [ht.1])) ht.2,
    s.attach.image tan, ?_⟩
  rintro t ⟨ht₁, ht₂⟩
  obtain ⟨a, ha, eq⟩ := p.active t
  have hη := p.eta_pos
  have hd : |t - a| < p.w0 := by
    by_contra! h
    have ht : t ∈ Set.Icc 1 (q : ℝ) := ⟨by linarith, by linarith⟩
    linarith [p.gap ht h, p.zeta_pos]
  have has : a ∈ s := by
    obtain ⟨_, _⟩ := abs_lt.mp (hd.trans_le p.w0_small.1)
    exact Finset.mem_filter.mpr ⟨ha, by constructor <;> linarith⟩
  exact ⟨tan ⟨a, has⟩, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), eq.symm⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

section

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

private theorem ec64359_3263_1_1 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec64359_3263_1_11 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_3263_1_5 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_3263_1_5 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_3263_1_5 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_3263_1_5 q p) → @LE.le Real Real.instLE (ec64359_3263_1_5 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec64359_3263_1_5 q p)

private theorem ec64359_3263_1_35 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_3263_1_5 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) ec64359_3263_1_12)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) ec64359_3263_1_12)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_3263_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_3263_1_5 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_3263_1_5 q p) → @LE.le Real Real.instLE (ec64359_3263_1_5 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_3263_1_5 q p) ec64359_3263_1_12) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_3263_1_11 q p ec64359_3263_1_12 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_3263_1_61 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec64359_3263_1_40 ec64359_3263_1_14) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec64359_3263_1_14) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec64359_3263_1_14) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec64359_3263_1_40 ec64359_3263_1_14 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec64359_3263_1_88 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84 ec64359_3263_1_17 ec64359_3263_1_84 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84

private theorem ec64359_3263_1_89 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_3263_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84

private theorem ec64359_3263_1_90 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_3263_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84

private theorem ec64359_3263_1_118 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84 ec64359_3263_1_4 ec64359_3263_1_31 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84 ec64359_3263_1_4 ec64359_3263_1_72 ec64359_3263_1_31 ec64359_3263_1_88

private theorem ec64359_3263_1_124 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_3263_1_45 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)

private theorem ec64359_3263_1_126 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_45 (ec64359_3263_1_123 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)

private theorem ec64359_3263_1_127 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)

private theorem ec64359_3263_1_128 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_3263_1_45 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)

private theorem ec64359_3263_1_129 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_3263_1_125 q p)

private theorem ec64359_3263_1_130 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_3263_1_125 q p)

private theorem ec64359_3263_1_131 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_3263_1_125 q p)

private theorem ec64359_3263_1_132 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_3263_1_125 q p)

private theorem ec64359_3263_1_133 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_3263_1_125 q p)

private theorem ec64359_3263_1_134 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_3263_1_125 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_3263_1_125 q p)

private theorem ec64359_3263_1_137 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_39 (ec64359_3263_1_119 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_39 ec64359_3263_1_75 (ec64359_3263_1_119 q p) (ec64359_3263_1_126 q p)

private theorem ec64359_3263_1_138 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_38 (ec64359_3263_1_115 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_38 (ec64359_3263_1_50 q p) (ec64359_3263_1_115 q p) (ec64359_3263_1_137 q p)

private theorem ec64359_3263_1_139 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_3263_1_72 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec64359_3263_1_17 ec64359_3263_1_84 (Nat.add ec64359_3263_1_32 ec64359_3263_1_41) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_3263_1_72 (nat_lit 0) (ec64359_3263_1_18 ec64359_3263_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec64359_3263_1_87) (ec64359_3263_1_89 ec64359_3263_1_4 ec64359_3263_1_72 ec64359_3263_1_31 ec64359_3263_1_88) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_3263_1_87 ec64359_3263_1_32 ec64359_3263_1_41 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_3263_1_87 ec64359_3263_1_27 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec64359_3263_1_87 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_3263_1_19 (nat_lit 0) ec64359_3263_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec64359_3263_1_87) (ec64359_3263_1_90 (nat_lit 1) ec64359_3263_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_3263_1_118) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_3263_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec64359_3263_1_19) ec64359_3263_1_72 ec64359_3263_1_28 ec64359_3263_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_3263_1_87 ec64359_3263_1_19 ec64359_3263_1_23 (nat_lit 10000) (ec64359_3263_1_89 (nat_lit 1) ec64359_3263_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_3263_1_118)) (ec64359_3263_1_90 ec64359_3263_1_4 ec64359_3263_1_72 ec64359_3263_1_31 ec64359_3263_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_3263_1_72 ec64359_3263_1_19 Bool.false (nat_lit 10000) (nat_lit 0) ec64359_3263_1_61)))

private theorem ec64359_3263_1_140 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)) (ec64359_3263_1_15 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_3263_1_45 ec64359_3263_1_37) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_124 q p ec64359_3263_1_37 (ec64359_3263_1_15 q p) (ec64359_3263_1_113 q p) (ec64359_3263_1_138 q p)

private theorem ec64359_3263_1_141 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_37 (ec64359_3263_1_113 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_37 (ec64359_3263_1_15 q p) (ec64359_3263_1_113 q p) (ec64359_3263_1_138 q p)

private theorem ec64359_3263_1_142 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_34 ec64359_3263_1_111 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_34 (ec64359_3263_1_48 q p) ec64359_3263_1_111 (ec64359_3263_1_141 q p)

private theorem ec64359_3263_1_143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_29 ec64359_3263_1_102 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_29 ec64359_3263_1_7 ec64359_3263_1_102 (ec64359_3263_1_142 q p)

private theorem ec64359_3263_1_144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_26 ec64359_3263_1_92 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_26 ec64359_3263_1_8 ec64359_3263_1_92 (ec64359_3263_1_143 q p)

private theorem ec64359_3263_1_145 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_24 ec64359_3263_1_82 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_24 ec64359_3263_1_9 ec64359_3263_1_82 (ec64359_3263_1_144 q p)

private theorem ec64359_3263_1_146 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_13 ec64359_3263_1_42 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_13 ec64359_3263_1_46 ec64359_3263_1_42 (ec64359_3263_1_145 q p)

private theorem ec64359_3263_1_147 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_3263_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_3263_1_45 ec64359_3263_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_128 q p ec64359_3263_1_13 ec64359_3263_1_46 ec64359_3263_1_42 (ec64359_3263_1_145 q p)

private theorem ec64359_3263_1_148 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) ec64359_3263_1_2 ec64359_3263_1_30 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_127 q p ec64359_3263_1_2 ec64359_3263_1_10 ec64359_3263_1_30 (ec64359_3263_1_146 q p)

private theorem ec64359_3263_1_149 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec64359_3263_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_3263_1_20 ec64359_3263_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_93 ec64359_3263_1_53) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_134 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_3263_1_20 ec64359_3263_1_8) ec64359_3263_1_10 ec64359_3263_1_93 ec64359_3263_1_53 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec64359_3263_1_125 q p) ec64359_3263_1_20 ec64359_3263_1_8 ec64359_3263_1_64 ec64359_3263_1_63 (ec64359_3263_1_131 q p ec64359_3263_1_9 ec64359_3263_1_60 (nat_lit 4) (ec64359_3263_1_128 q p ec64359_3263_1_24 ec64359_3263_1_9 ec64359_3263_1_82 (ec64359_3263_1_144 q p))) (ec64359_3263_1_128 q p ec64359_3263_1_26 ec64359_3263_1_8 ec64359_3263_1_92 (ec64359_3263_1_143 q p))) (ec64359_3263_1_124 q p ec64359_3263_1_2 ec64359_3263_1_10 ec64359_3263_1_30 (ec64359_3263_1_146 q p))

private theorem ec64359_3263_1_150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_93 ec64359_3263_1_53) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_149 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec64359_3263_1_151 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.mul (Nat.succ (nat_lit 319)) ec64359_3263_1_109) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_133 q p ec64359_3263_1_109 Bool.false (nat_lit 319) (ec64359_3263_1_150 q p)

private theorem ec64359_3263_1_152 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) ec64359_3263_1_91 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_110 ec64359_3263_1_91) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p ec64359_3263_1_110 ec64359_3263_1_91 Bool.false Bool.false (ec64359_3263_1_151 q p)

private theorem ec64359_3263_1_153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_97 ec64359_3263_1_107) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p ec64359_3263_1_97 ec64359_3263_1_107 Bool.false Bool.false (ec64359_3263_1_133 q p ec64359_3263_1_94 Bool.false (nat_lit 4) (ec64359_3263_1_132 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec64359_3263_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec64359_3263_1_7) ec64359_3263_1_62 ec64359_3263_1_68 (ec64359_3263_1_131 q p ec64359_3263_1_46 ec64359_3263_1_57 (nat_lit 594) (ec64359_3263_1_147 q p)) (ec64359_3263_1_130 q p ec64359_3263_1_7 ec64359_3263_1_66 (nat_lit 256) (ec64359_3263_1_124 q p ec64359_3263_1_29 ec64359_3263_1_7 ec64359_3263_1_102 (ec64359_3263_1_142 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (ec64359_3263_1_133 q p ec64359_3263_1_106 Bool.false (nat_lit 319) (ec64359_3263_1_132 q p ec64359_3263_1_75 (ec64359_3263_1_15 q p) ec64359_3263_1_81 ec64359_3263_1_73 (ec64359_3263_1_128 q p ec64359_3263_1_39 ec64359_3263_1_75 (ec64359_3263_1_119 q p) (ec64359_3263_1_126 q p)) (ec64359_3263_1_140 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec64359_3263_1_72 (ec64359_3263_1_5 q p) (ec64359_3263_1_1 q p) ec64359_3263_1_139)))

private theorem ec64359_3263_1_154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_85 ec64359_3263_1_117) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p ec64359_3263_1_85 ec64359_3263_1_117 Bool.false Bool.false (ec64359_3263_1_133 q p ec64359_3263_1_83 Bool.false (nat_lit 4249) (ec64359_3263_1_134 q p ec64359_3263_1_19 ec64359_3263_1_46 ec64359_3263_1_51 ec64359_3263_1_56 (ec64359_3263_1_128 q p (nat_lit 1) ec64359_3263_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64976)) (ec64359_3263_1_148 q p)) (ec64359_3263_1_124 q p ec64359_3263_1_13 ec64359_3263_1_46 ec64359_3263_1_42 (ec64359_3263_1_145 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_3263_1_46 ec64359_3263_1_19 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo))) (ec64359_3263_1_129 q p ec64359_3263_1_104 ec64359_3263_1_108 Bool.false Bool.false (ec64359_3263_1_133 q p ec64359_3263_1_101 Bool.false (nat_lit 31) (ec64359_3263_1_134 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 130) (ec64359_3263_1_15 q p)) (ec64359_3263_1_48 q p) ec64359_3263_1_79 ec64359_3263_1_71 (ec64359_3263_1_131 q p (ec64359_3263_1_15 q p) ec64359_3263_1_74 (nat_lit 130) (ec64359_3263_1_128 q p ec64359_3263_1_37 (ec64359_3263_1_15 q p) (ec64359_3263_1_113 q p) (ec64359_3263_1_138 q p))) (ec64359_3263_1_124 q p ec64359_3263_1_34 (ec64359_3263_1_48 q p) ec64359_3263_1_111 (ec64359_3263_1_141 q p)) (ec64359_3263_1_35 q p).2.1)) (ec64359_3263_1_133 q p ec64359_3263_1_105 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_3263_1_125 q p) (ec64359_3263_1_50 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120) (ec64359_3263_1_15 q p)) ec64359_3263_1_76 ec64359_3263_1_78 (ec64359_3263_1_128 q p ec64359_3263_1_38 (ec64359_3263_1_50 q p) (ec64359_3263_1_115 q p) (ec64359_3263_1_137 q p)) (ec64359_3263_1_130 q p (ec64359_3263_1_15 q p) ec64359_3263_1_73 (nat_lit 120) (ec64359_3263_1_140 q p)) (ec64359_3263_1_11 q p ec64359_3263_1_16 (@Eq.refl Bool Bool.true)).2.2.1)))

private theorem ec64359_3263_1_155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_110 ec64359_3263_1_91) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_152 q p (ec64359_3263_1_133 q p ec64359_3263_1_86 Bool.false (nat_lit 1279) (ec64359_3263_1_134 q p ec64359_3263_1_46 ec64359_3263_1_9 ec64359_3263_1_57 ec64359_3263_1_59 (ec64359_3263_1_147 q p) (ec64359_3263_1_124 q p ec64359_3263_1_24 ec64359_3263_1_9 ec64359_3263_1_82 (ec64359_3263_1_144 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

private theorem ec64359_3263_1_156 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_98 ec64359_3263_1_114) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p ec64359_3263_1_98 ec64359_3263_1_114 Bool.false Bool.false (ec64359_3263_1_133 q p ec64359_3263_1_95 Bool.false (nat_lit 319) (ec64359_3263_1_134 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_3263_1_7) ec64359_3263_1_8 ec64359_3263_1_69 ec64359_3263_1_65 (ec64359_3263_1_131 q p ec64359_3263_1_7 ec64359_3263_1_67 (nat_lit 4) (ec64359_3263_1_128 q p ec64359_3263_1_29 ec64359_3263_1_7 ec64359_3263_1_102 (ec64359_3263_1_142 q p))) (ec64359_3263_1_124 q p ec64359_3263_1_26 ec64359_3263_1_8 ec64359_3263_1_92 (ec64359_3263_1_143 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec64359_3263_1_153 q p)

private theorem ec64359_3263_1_157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_99 ec64359_3263_1_116) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p ec64359_3263_1_99 ec64359_3263_1_116 Bool.false Bool.false (ec64359_3263_1_133 q p ec64359_3263_1_96 Bool.false (nat_lit 319) (ec64359_3263_1_134 q p ec64359_3263_1_10 ec64359_3263_1_75 ec64359_3263_1_54 ec64359_3263_1_80 (ec64359_3263_1_128 q p ec64359_3263_1_2 ec64359_3263_1_10 ec64359_3263_1_30 (ec64359_3263_1_146 q p)) (ec64359_3263_1_124 q p ec64359_3263_1_39 ec64359_3263_1_75 (ec64359_3263_1_119 q p) (ec64359_3263_1_126 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec64359_3263_1_72 Bool.false (nat_lit 10000) (nat_lit 1) ec64359_3263_1_61))) (ec64359_3263_1_155 q p)

private theorem ec64359_3263_1_158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) ec64359_3263_1_121 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_122 ec64359_3263_1_121) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p ec64359_3263_1_122 ec64359_3263_1_121 Bool.false Bool.false (ec64359_3263_1_157 q p)

private theorem ec64359_3263_1_159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add ec64359_3263_1_122 ec64359_3263_1_121) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_158 q p (ec64359_3263_1_156 q p)

private theorem ec64359_3263_1_160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_133 q p

private theorem ec64359_3263_1_161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 64976) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 64976) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 64976) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_3263_1_45 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_124 q p

private theorem ec64359_3263_1_165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_3263_1_125 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_3263_1_129 q p

private theorem ec64359_3263_1_168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec64359_3263_1_44 q p) (ec64359_3263_1_43 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec64359_3263_1_44 q p) (ec64359_3263_1_43 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 64976) ec64359_3263_1_45 (ec64359_3263_1_123 q p) (Nat.add ec64359_3263_1_135 ec64359_3263_1_136) (ec64359_3263_1_165 q p ec64359_3263_1_135 ec64359_3263_1_136 Bool.true Bool.false (ec64359_3263_1_165 q p ec64359_3263_1_112 ec64359_3263_1_120 Bool.true Bool.false (ec64359_3263_1_165 q p ec64359_3263_1_103 ec64359_3263_1_58 Bool.false Bool.true (ec64359_3263_1_160 q p ec64359_3263_1_100 Bool.false (nat_lit 31) (ec64359_3263_1_132 q p (ec64359_3263_1_166 q p) (ec64359_3263_1_163 q p) ec64359_3263_1_70 ec64359_3263_1_77 (ec64359_3263_1_128 q p ec64359_3263_1_34 (ec64359_3263_1_166 q p) ec64359_3263_1_111 (ec64359_3263_1_141 q p)) (ec64359_3263_1_161 q p ec64359_3263_1_38 (ec64359_3263_1_163 q p) (ec64359_3263_1_115 q p) (ec64359_3263_1_137 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_3263_1_164 q p) (ec64359_3263_1_162 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (ec64359_3263_1_162 q p) (ec64359_3263_1_164 q p) h) ((ec64359_3263_1_35 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_3263_1_72 (ec64359_3263_1_5 q p) ec64359_3263_1_139 (ec64359_3263_1_1 q p)))))) (ec64359_3263_1_160 q p ec64359_3263_1_55 Bool.true (nat_lit 4249) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_3263_1_167 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_3263_1_19 (nat_lit 0) ec64359_3263_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_3263_1_167 q p)) (ec64359_3263_1_161 q p (nat_lit 1) ec64359_3263_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 64976)) (ec64359_3263_1_148 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec64359_3263_1_154 q p)) (ec64359_3263_1_159 q p)) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem contact_zone : l.contact ⊆ l.zone p.k := by
  rintro P ⟨⟨⟨hl, hu⟩, hs⟩, he⟩
  have hin : P 0 / p.k ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [p.eta_pos], by linarith [p.eta_pos]⟩
  have hp : 0 < P 0 := lt_of_lt_of_le zero_lt_one (hz_one p.k_pos hin.1)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    linarith [l.gap _ hin h, p.zeta_pos]
  · rw [← le_div_iff₀ hp]
    exact le_trans (by linarith [p.T_pos]) hs.1
  · rw [← div_lt_iff₀ hp]
    exact hs.2.trans_lt (by 
                              exact (@Classical.byContradiction (@LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec64359_3263_1_44 q p) (ec64359_3263_1_43 q p)) (ec64359_3263_1_168 q p)))

private theorem ec64359_4088_1_26 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec64359_4088_1_52 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (@LT.lt Real Real.instLT (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec64359_4088_1_45 q p)

private theorem ec64359_4088_1_59 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec64359_4088_1_45 q p)

private theorem ec64359_4088_1_67 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0)

private theorem ec64359_4088_1_97 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) y) :=
  ec64359_4088_1_67 (nat_lit 1)

private theorem ec64359_4088_1_105 :
    ∀ (b : Nat), @LE.le Nat instLENat ec64359_4088_1_63 b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec64359_4088_1_63) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec64359_4088_1_63

private theorem ec64359_4088_1_113 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec64359_4088_1_65) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec64359_4088_1_65

private theorem ec64359_4088_1_114 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec64359_4088_1_65) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_65 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec64359_4088_1_65

private theorem ec64359_4088_1_130 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec64359_4088_1_65) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec64359_4088_1_65

private theorem ec64359_4088_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec64359_4088_1_65), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 s ec64359_4088_1_65 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec64359_4088_1_65

private theorem ec64359_4088_1_148 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec64359_4088_1_65) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec64359_4088_1_65 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec64359_4088_1_65

private theorem ec64359_4088_1_322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_58)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_4088_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_58) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_59 q p ec64359_4088_1_58 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_4088_1_323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_4088_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_59 q p ec64359_4088_1_78 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_4088_1_324 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_79)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_79)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_4088_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_79) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_59 q p ec64359_4088_1_79 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_4088_1_328 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_63)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_4088_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_59 q p ec64359_4088_1_63 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec64359_4088_1_400 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_391 → @LE.le Real Real.instLE ec64359_4088_1_391 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_391

private theorem ec64359_4088_1_415 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_4088_1_394 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_394 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_394 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_394 q p))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_394 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec64359_4088_1_394 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_394 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_394 q p))) (@LE.le Real Real.instLE (ec64359_4088_1_394 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec64359_4088_1_394 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec64359_4088_1_394 q p)

private theorem ec64359_4088_1_417 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_398 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_398 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_398 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_398 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p))) (@LE.le Real Real.instLE (ec64359_4088_1_398 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec64359_4088_1_398 q p)

private theorem ec64359_4088_1_421 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_395 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_395 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_395 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_395 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p))) (@LE.le Real Real.instLE (ec64359_4088_1_395 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec64359_4088_1_395 q p)

private theorem ec64359_4088_1_424 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_394 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_394 q p))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_394 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec64359_4088_1_394 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_394 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_394 q p))) (@LE.le Real Real.instLE (ec64359_4088_1_394 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec64359_4088_1_394 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_415 q p).2

private theorem ec64359_4088_1_425 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_4088_1_394 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_394 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_415 q p).1

private theorem ec64359_4088_1_460 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_443 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_443 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true y))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec64359_4088_1_443 q p)

private theorem ec64359_4088_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec64359_4088_1_384 ec64359_4088_1_87) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec64359_4088_1_87) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec64359_4088_1_87) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec64359_4088_1_384 ec64359_4088_1_87 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec64359_4088_1_514 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_98 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LT.lt Real Real.instLT (ec64359_4088_1_98 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_98 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec64359_4088_1_98 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_98 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE (ec64359_4088_1_98 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_98 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec64359_4088_1_98 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_98 q p) → @LE.le Real Real.instLE (ec64359_4088_1_98 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_443 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_98 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_443 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_98 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_460 q p (ec64359_4088_1_98 q p)

private theorem ec64359_4088_1_523 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec64359_4088_1_403) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec64359_4088_1_109)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_4088_1_403 ec64359_4088_1_109 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec64359_4088_1_590 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 ec64359_4088_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 ec64359_4088_1_547) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_65 d) :=
  ec64359_4088_1_113 ec64359_4088_1_547

private theorem ec64359_4088_1_591 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 ec64359_4088_1_547 ec64359_4088_1_65 ec64359_4088_1_547 :=
  ec64359_4088_1_136 ec64359_4088_1_547

private theorem ec64359_4088_1_592 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 ec64359_4088_1_547 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_65 ec64359_4088_1_547) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_65 d) :=
  ec64359_4088_1_114 ec64359_4088_1_547

private theorem ec64359_4088_1_615 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), (@LE.le Real Real.instLE (ec64359_4088_1_593 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_593 P) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_593 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec64359_4088_1_666 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_438 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LT.lt Real Real.instLT (ec64359_4088_1_438 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_438 q p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec64359_4088_1_438 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_438 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE (ec64359_4088_1_438 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_438 q p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec64359_4088_1_438 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_443 q p) → @LE.le Real Real.instLE (ec64359_4088_1_443 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_438 q p) → @LE.le Real Real.instLE (ec64359_4088_1_438 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_443 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_438 q p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_443 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_438 q p)))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_460 q p (ec64359_4088_1_438 q p)

private theorem ec64359_4088_1_828 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729

private theorem ec64359_4088_1_833 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729

private theorem ec64359_4088_1_843 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 ec64359_4088_1_66 ec64359_4088_1_729 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729

private theorem ec64359_4088_1_901 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_593 P) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_593 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_397 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (hx : @LE.le Real Real.instLE (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_593 P) (ec64359_4088_1_397 q p) hx

private theorem ec64359_4088_1_1193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_548 q p) → @LE.le Real Real.instLE (ec64359_4088_1_853 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_548 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_853 q p P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_548 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec64359_4088_1_853 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_548 q p) → @LE.le Real Real.instLE (ec64359_4088_1_548 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_853 q p P) → @LE.le Real Real.instLE (ec64359_4088_1_853 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_548 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_853 q p P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_548 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_853 q p P))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)).2.2.2.2.2

private theorem ec64359_4088_1_1238 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_65 ec64359_4088_1_547 ec64359_4088_1_20 ec64359_4088_1_262 :=
  ec64359_4088_1_130 ec64359_4088_1_547 ec64359_4088_1_20 ec64359_4088_1_391 ec64359_4088_1_262 ec64359_4088_1_591

private theorem ec64359_4088_1_1374 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), (@LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_1361 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_1361 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec64359_4088_1_1378 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_1361 q p P) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1361 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1361 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec64359_4088_1_1361 q p P)).2.1

private theorem ec64359_4088_1_1512 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 ec64359_4088_1_16 ec64359_4088_1_261 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 ec64359_4088_1_16 ec64359_4088_1_549 ec64359_4088_1_261 ec64359_4088_1_843

private theorem ec64359_4088_1_1586 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_938 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_593 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_593 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_4088_1_938 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec64359_4088_1_395 q p) (ec64359_4088_1_593 P)).2.2.2.2.2.1 (ec64359_4088_1_52 q p ec64359_4088_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 60))).1)

private theorem ec64359_4088_1_1590 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_730 q p) → @LT.lt Real Real.instLT (ec64359_4088_1_1361 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_730 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_1361 q p P) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_730 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec64359_4088_1_1361 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_730 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_1361 q p P) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_730 q p) → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_730 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_1361 q p P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_730 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_730 q p) → @LE.le Real Real.instLE (ec64359_4088_1_730 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_1361 q p P) → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_730 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1361 q p P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_730 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1361 q p P))))))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)).2

private theorem ec64359_4088_1_1592 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_730 q p) → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_730 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_1361 q p P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_730 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_730 q p) → @LE.le Real Real.instLE (ec64359_4088_1_730 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_1361 q p P) → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_730 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1361 q p P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_730 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1361 q p P))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec64359_4088_1_1590 q p P).2.2.2.2

private theorem ec64359_4088_1_1595 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_730 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1361 q p P))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec64359_4088_1_1592 q p P).2.2.2.2.2.1

private theorem ec64359_4088_1_1635 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec64359_4088_1_1361 q p P)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec64359_4088_1_1361 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec64359_4088_1_1182 q p P))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec64359_4088_1_1361 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec64359_4088_1_1182 q p P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_97 (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1182 q p P)

private theorem ec64359_4088_1_1659 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec64359_4088_1_1196 q p P) (ec64359_4088_1_1594 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1196 q p P) (ec64359_4088_1_1594 q p P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec64359_4088_1_1196 q p P) (ec64359_4088_1_1594 q p P)

private theorem ec64359_4088_1_1805 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_139 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P)

private theorem ec64359_4088_1_1806 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P)

private theorem ec64359_4088_1_1807 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_139 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P)

private theorem ec64359_4088_1_1809 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P)

private theorem ec64359_4088_1_1810 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1808 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_1808 q p P)

private theorem ec64359_4088_1_1811 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1808 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1808 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1808 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1808 q p P)

private theorem ec64359_4088_1_1820 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P)

private theorem ec64359_4088_1_1821 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_209 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P)

private theorem ec64359_4088_1_1822 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_194 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P)

private theorem ec64359_4088_1_1823 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_209 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P)

private theorem ec64359_4088_1_1824 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P)

private theorem ec64359_4088_1_1825 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P)

private theorem ec64359_4088_1_1827 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P)

private theorem ec64359_4088_1_1829 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_194 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P)

private theorem ec64359_4088_1_1830 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1828 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1828 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1828 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_1828 q p P)

private theorem ec64359_4088_1_1831 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1826 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1826 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_1826 q p P)

private theorem ec64359_4088_1_1832 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1828 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1828 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_1828 q p P)

private theorem ec64359_4088_1_1833 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1828 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1828 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1828 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1828 q p P)

private theorem ec64359_4088_1_1834 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1826 q p P)

private theorem ec64359_4088_1_1880 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_577 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)

private theorem ec64359_4088_1_1882 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)

private theorem ec64359_4088_1_1883 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)

private theorem ec64359_4088_1_1884 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_577 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)

private theorem ec64359_4088_1_1887 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_1881 q p P)

private theorem ec64359_4088_1_1888 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_1881 q p P)

private theorem ec64359_4088_1_1889 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_1881 q p P)

private theorem ec64359_4088_1_1890 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_1881 q p P)

private theorem ec64359_4088_1_1891 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_1881 q p P)

private theorem ec64359_4088_1_1893 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1881 q p P)

private theorem ec64359_4088_1_1927 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_391 :=
  ec64359_4088_1_148 ec64359_4088_1_547 ec64359_4088_1_522 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_391 (nat_lit 0) ec64359_4088_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec64359_4088_1_594) (ec64359_4088_1_590 ec64359_4088_1_20 ec64359_4088_1_391 ec64359_4088_1_262 ec64359_4088_1_591) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_4088_1_594 ec64359_4088_1_275 ec64359_4088_1_386 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_4088_1_594 ec64359_4088_1_202 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec64359_4088_1_594 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_149 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec64359_4088_1_594) (ec64359_4088_1_592 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec64359_4088_1_1238) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_4088_1_594 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec64359_4088_1_109) ec64359_4088_1_391 ec64359_4088_1_180 ec64359_4088_1_187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_4088_1_594 ec64359_4088_1_109 ec64359_4088_1_123 (nat_lit 2) (ec64359_4088_1_590 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec64359_4088_1_1238)) (ec64359_4088_1_592 ec64359_4088_1_20 ec64359_4088_1_391 ec64359_4088_1_262 ec64359_4088_1_591) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_4088_1_391 ec64359_4088_1_109 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))

private theorem ec64359_4088_1_1934 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_98 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_400 (ec64359_4088_1_98 q p) ec64359_4088_1_1927 (ec64359_4088_1_105 (ec64359_4088_1_21 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p))

private theorem ec64359_4088_1_1965 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_549 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 (Nat.add ec64359_4088_1_279 ec64359_4088_1_385) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_549 (nat_lit 0) (ec64359_4088_1_95 ec64359_4088_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec64359_4088_1_824) (ec64359_4088_1_828 ec64359_4088_1_16 ec64359_4088_1_549 ec64359_4088_1_261 ec64359_4088_1_843) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_4088_1_824 ec64359_4088_1_279 ec64359_4088_1_385 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_4088_1_824 ec64359_4088_1_203 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec64359_4088_1_824 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec64359_4088_1_824) (ec64359_4088_1_833 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_4088_1_1512) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_4088_1_824 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec64359_4088_1_109) ec64359_4088_1_549 ec64359_4088_1_186 ec64359_4088_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_4088_1_824 ec64359_4088_1_109 ec64359_4088_1_116 (nat_lit 10000) (ec64359_4088_1_828 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_4088_1_1512)) (ec64359_4088_1_833 ec64359_4088_1_16 ec64359_4088_1_549 ec64359_4088_1_261 ec64359_4088_1_843) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_4088_1_549 ec64359_4088_1_109 Bool.false (nat_lit 10000) (nat_lit 0) ec64359_4088_1_492)))

private theorem ec64359_4088_1_1971 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec64359_4088_1_549) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec64359_4088_1_549 (ec64359_4088_1_45 q p) (ec64359_4088_1_26 q p) ec64359_4088_1_1965

private theorem ec64359_4088_1_1972 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_45 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_549 (ec64359_4088_1_45 q p) ec64359_4088_1_1965 (ec64359_4088_1_26 q p)

private theorem ec64359_4088_1_1974 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_323 q p).1 (ec64359_4088_1_1972 q p)

private theorem ec64359_4088_1_1977 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_417 q p).2.1 ((ec64359_4088_1_322 q p).1 (ec64359_4088_1_1972 q p))

private theorem ec64359_4088_1_1978 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_394 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_424 q p).1 ((ec64359_4088_1_324 q p).1 (ec64359_4088_1_1972 q p))

private theorem ec64359_4088_1_1991 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)

private theorem ec64359_4088_1_1992 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)

private theorem ec64359_4088_1_1993 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)

private theorem ec64359_4088_1_1994 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_626 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)

private theorem ec64359_4088_1_1995 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)

private theorem ec64359_4088_1_1997 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)

private theorem ec64359_4088_1_1998 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)

private theorem ec64359_4088_1_2000 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)

private theorem ec64359_4088_1_2001 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2002 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2003 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2006 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2008 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2009 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2010 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2011 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2012 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2013 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2014 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2015 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2016 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2017 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_1996 q p P)

private theorem ec64359_4088_1_2018 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2026 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_72 q p) ec64359_4088_1_987 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec64359_4088_1_72 q p)) (Nat.mul n ec64359_4088_1_987) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2008 q p P (ec64359_4088_1_72 q p) ec64359_4088_1_987

private theorem ec64359_4088_1_2034 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)

private theorem ec64359_4088_1_2036 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)

private theorem ec64359_4088_1_2038 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_622 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)

private theorem ec64359_4088_1_2039 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)

private theorem ec64359_4088_1_2040 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_625 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)

private theorem ec64359_4088_1_2041 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_621 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)

private theorem ec64359_4088_1_2042 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)

private theorem ec64359_4088_1_2043 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)

private theorem ec64359_4088_1_2044 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)

private theorem ec64359_4088_1_2045 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)

private theorem ec64359_4088_1_2047 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461128) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461128) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461128) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_625 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)

private theorem ec64359_4088_1_2048 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276461080) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276461080) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276461080) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_621 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)

private theorem ec64359_4088_1_2049 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_622 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)

private theorem ec64359_4088_1_2050 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)

private theorem ec64359_4088_1_2052 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)

private theorem ec64359_4088_1_2054 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)

private theorem ec64359_4088_1_2055 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1276723272) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1276723272) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1276723272) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)

private theorem ec64359_4088_1_2056 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)

private theorem ec64359_4088_1_2057 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)

private theorem ec64359_4088_1_2058 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)

private theorem ec64359_4088_1_2060 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_2037 q p P)

private theorem ec64359_4088_1_2061 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2062 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_2037 q p P)

private theorem ec64359_4088_1_2064 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2065 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_2035 q p P)

private theorem ec64359_4088_1_2066 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2067 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_2035 q p P)

private theorem ec64359_4088_1_2068 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_2037 q p P)

private theorem ec64359_4088_1_2070 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2071 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2072 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2073 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_2046 q p P)

private theorem ec64359_4088_1_2074 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_2037 q p P)

private theorem ec64359_4088_1_2075 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_2035 q p P)

private theorem ec64359_4088_1_2076 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_2046 q p P)

private theorem ec64359_4088_1_2077 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2078 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_2046 q p P)

private theorem ec64359_4088_1_2079 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_2037 q p P)

private theorem ec64359_4088_1_2080 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_2046 q p P)

private theorem ec64359_4088_1_2081 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2082 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_2046 q p P)

private theorem ec64359_4088_1_2083 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_2037 q p P)

private theorem ec64359_4088_1_2084 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2085 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_2046 q p P)

private theorem ec64359_4088_1_2086 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2087 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_2035 q p P)

private theorem ec64359_4088_1_2088 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2089 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_2035 q p P)

private theorem ec64359_4088_1_2090 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2091 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_2035 q p P)

private theorem ec64359_4088_1_2092 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_2037 q p P)

private theorem ec64359_4088_1_2093 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2094 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2095 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2096 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_2046 q p P)

private theorem ec64359_4088_1_2097 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_2035 q p P)

private theorem ec64359_4088_1_2099 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_2053 q p P)

private theorem ec64359_4088_1_2100 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_2046 q p P)

private theorem ec64359_4088_1_2101 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_2037 q p P)

private theorem ec64359_4088_1_2102 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_2035 q p P)

private theorem ec64359_4088_1_2107 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P) ec64359_4088_1_65 (ec64359_4088_1_1670 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1806 q p P ec64359_4088_1_65 (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1670 q p P) (ec64359_4088_1_1809 q p P)

private theorem ec64359_4088_1_2108 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P)) (ec64359_4088_1_1667 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_139 ec64359_4088_1_65) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1805 q p P ec64359_4088_1_65 (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1670 q p P) (ec64359_4088_1_1809 q p P)

private theorem ec64359_4088_1_2116 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) ec64359_4088_1_145 (ec64359_4088_1_1696 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1820 q p P ec64359_4088_1_145 (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1696 q p P) (ec64359_4088_1_1827 q p P)

private theorem ec64359_4088_1_2117 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) ec64359_4088_1_128 (ec64359_4088_1_1697 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1824 q p P ec64359_4088_1_128 (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1697 q p P) (ec64359_4088_1_1825 q p P)

private theorem ec64359_4088_1_2118 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P)) (ec64359_4088_1_1667 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_194 ec64359_4088_1_128) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1822 q p P ec64359_4088_1_128 (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1697 q p P) (ec64359_4088_1_1825 q p P)

private theorem ec64359_4088_1_2119 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_565 (ec64359_4088_1_1847 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_565 (ec64359_4088_1_877 q p P) (ec64359_4088_1_1847 q p P) (ec64359_4088_1_1882 q p P)

private theorem ec64359_4088_1_2120 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_98 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_514 q p).1 (ec64359_4088_1_1977 q p) (ec64359_4088_1_1934 q p)

private theorem ec64359_4088_1_2121 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P) ec64359_4088_1_20 (ec64359_4088_1_1213 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1806 q p P ec64359_4088_1_20 (ec64359_4088_1_1594 q p P) (ec64359_4088_1_1213 q p P) (ec64359_4088_1_2107 q p P)

private theorem ec64359_4088_1_2122 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1594 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_139 ec64359_4088_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1807 q p P ec64359_4088_1_20 (ec64359_4088_1_1594 q p P) (ec64359_4088_1_1213 q p P) (ec64359_4088_1_2107 q p P)

private theorem ec64359_4088_1_2123 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) ec64359_4088_1_62 (ec64359_4088_1_1672 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1824 q p P ec64359_4088_1_62 (ec64359_4088_1_437 q p) (ec64359_4088_1_1672 q p P) (ec64359_4088_1_2117 q p P)

private theorem ec64359_4088_1_2124 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) ec64359_4088_1_88 (ec64359_4088_1_1671 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1820 q p P ec64359_4088_1_88 (ec64359_4088_1_437 q p) (ec64359_4088_1_1671 q p P) (ec64359_4088_1_2116 q p P)

private theorem ec64359_4088_1_2126 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_443 q p) (ec64359_4088_1_438 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_666 q p).1 (ec64359_4088_1_1977 q p) ((ec64359_4088_1_421 q p).2.1 (ec64359_4088_1_1974 q p))

private theorem ec64359_4088_1_2128 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_1594 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_1361 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_1361 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_4088_1_1594 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_4088_1_1592 q p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_750 q p) (ec64359_4088_1_2126 q p)))

private theorem ec64359_4088_1_2129 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) ec64359_4088_1_32 (ec64359_4088_1_1215 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1824 q p P ec64359_4088_1_32 (ec64359_4088_1_1594 q p P) (ec64359_4088_1_1215 q p P) (ec64359_4088_1_2123 q p P)

private theorem ec64359_4088_1_2130 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) ec64359_4088_1_43 (ec64359_4088_1_1212 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1820 q p P ec64359_4088_1_43 (ec64359_4088_1_1594 q p P) (ec64359_4088_1_1212 q p P) (ec64359_4088_1_2124 q p P)

private theorem ec64359_4088_1_2131 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_555 (ec64359_4088_1_1836 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_555 (ec64359_4088_1_561 q p) (ec64359_4088_1_1836 q p P) (ec64359_4088_1_2119 q p P)

private theorem ec64359_4088_1_2132 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P)) (ec64359_4088_1_1196 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_209 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1823 q p P (nat_lit 1) (ec64359_4088_1_1196 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec64359_4088_1_2130 q p P)

private theorem ec64359_4088_1_2133 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_599 (ec64359_4088_1_1976 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_599 ec64359_4088_1_57 (ec64359_4088_1_1976 q p P) (ec64359_4088_1_1997 q p P)

private theorem ec64359_4088_1_2134 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_607 (ec64359_4088_1_1975 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_607 ec64359_4088_1_57 (ec64359_4088_1_1975 q p P) (ec64359_4088_1_2000 q p P)

private theorem ec64359_4088_1_2135 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_603 (ec64359_4088_1_2020 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_603 ec64359_4088_1_57 (ec64359_4088_1_2020 q p P) (ec64359_4088_1_2036 q p P)

private theorem ec64359_4088_1_2136 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_596 (ec64359_4088_1_2022 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_596 ec64359_4088_1_57 (ec64359_4088_1_2022 q p P) (ec64359_4088_1_2056 q p P)

private theorem ec64359_4088_1_2137 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_598 (ec64359_4088_1_2023 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_598 ec64359_4088_1_57 (ec64359_4088_1_2023 q p P) (ec64359_4088_1_2058 q p P)

private theorem ec64359_4088_1_2138 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_601 (ec64359_4088_1_2024 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_601 ec64359_4088_1_57 (ec64359_4088_1_2024 q p P) (ec64359_4088_1_2057 q p P)

private theorem ec64359_4088_1_2139 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_605 (ec64359_4088_1_2021 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_605 ec64359_4088_1_57 (ec64359_4088_1_2021 q p P) (ec64359_4088_1_2054 q p P)

private theorem ec64359_4088_1_2140 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_544 (ec64359_4088_1_1776 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_544 (ec64359_4088_1_1205 q p P) (ec64359_4088_1_1776 q p) (ec64359_4088_1_2131 q p P)

private theorem ec64359_4088_1_2141 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_529 (ec64359_4088_1_1770 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_529 ec64359_4088_1_57 (ec64359_4088_1_1770 q p) (ec64359_4088_1_2140 q p P)

private theorem ec64359_4088_1_2143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_583 (ec64359_4088_1_1963 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_583 (ec64359_4088_1_416 q p) (ec64359_4088_1_1963 q p P) (ec64359_4088_1_2134 q p P)

private theorem ec64359_4088_1_2144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_578 (ec64359_4088_1_1964 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_578 (ec64359_4088_1_416 q p) (ec64359_4088_1_1964 q p P) (ec64359_4088_1_2133 q p P)

private theorem ec64359_4088_1_2145 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_511 (ec64359_4088_1_1755 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_511 ec64359_4088_1_51 (ec64359_4088_1_1755 q p) (ec64359_4088_1_2141 q p P)

private theorem ec64359_4088_1_2146 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_586 (ec64359_4088_1_1987 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_586 (ec64359_4088_1_416 q p) (ec64359_4088_1_1987 q p P) (ec64359_4088_1_2135 q p P)

private theorem ec64359_4088_1_2147 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_581 (ec64359_4088_1_1989 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_581 (ec64359_4088_1_416 q p) (ec64359_4088_1_1989 q p P) (ec64359_4088_1_2137 q p P)

private theorem ec64359_4088_1_2148 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_582 (ec64359_4088_1_1990 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_582 (ec64359_4088_1_416 q p) (ec64359_4088_1_1990 q p P) (ec64359_4088_1_2138 q p P)

private theorem ec64359_4088_1_2149 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_584 (ec64359_4088_1_1988 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_584 (ec64359_4088_1_416 q p) (ec64359_4088_1_1988 q p P) (ec64359_4088_1_2136 q p P)

private theorem ec64359_4088_1_2150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_580 (ec64359_4088_1_1986 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_580 (ec64359_4088_1_416 q p) (ec64359_4088_1_1986 q p P) (ec64359_4088_1_2139 q p P)

private theorem ec64359_4088_1_2154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_490 (ec64359_4088_1_1744 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_490 ec64359_4088_1_50 (ec64359_4088_1_1744 q p) (ec64359_4088_1_2145 q p P)

private theorem ec64359_4088_1_2156 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_416 q p))) ec64359_4088_1_1148 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec64359_4088_1_1999 q p P) (ec64359_4088_1_416 q p) ec64359_4088_1_1148 (ec64359_4088_1_1998 q p P ec64359_4088_1_578 (ec64359_4088_1_416 q p) (ec64359_4088_1_1964 q p P) (ec64359_4088_1_2133 q p P))

private theorem ec64359_4088_1_2159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1660 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1808 q p P) (Nat.add ec64359_4088_1_293 ec64359_4088_1_407) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_1808 q p P) (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1660 q p P) ec64359_4088_1_293 ec64359_4088_1_407 (ec64359_4088_1_1807 q p P ec64359_4088_1_65 (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1670 q p P) (ec64359_4088_1_1809 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_1808 q p P) (ec64359_4088_1_1196 q p P) (ec64359_4088_1_1594 q p P) ec64359_4088_1_181 ec64359_4088_1_228 (ec64359_4088_1_1805 q p P (nat_lit 1) (ec64359_4088_1_1196 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec64359_4088_1_2121 q p P)) (ec64359_4088_1_1805 q p P ec64359_4088_1_20 (ec64359_4088_1_1594 q p P) (ec64359_4088_1_1213 q p P) (ec64359_4088_1_2107 q p P)))

private theorem ec64359_4088_1_2160 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1808 q p P) (Nat.add ec64359_4088_1_293 ec64359_4088_1_407) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2159 q p P (ec64359_4088_1_1659 q p P)

private theorem ec64359_4088_1_2172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1808 q p P) ec64359_4088_1_254 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1808 q p P) (Nat.add ec64359_4088_1_537 ec64359_4088_1_254) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1811 q p P ec64359_4088_1_537 ec64359_4088_1_254 Bool.false Bool.false (ec64359_4088_1_2160 q p P)

private theorem ec64359_4088_1_2175 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_478 (ec64359_4088_1_1717 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_478 (ec64359_4088_1_416 q p) (ec64359_4088_1_1717 q p) (ec64359_4088_1_2154 q p P)

private theorem ec64359_4088_1_2180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_568 (ec64359_4088_1_1951 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_568 ec64359_4088_1_50 (ec64359_4088_1_1951 q p P) (ec64359_4088_1_2144 q p P)

private theorem ec64359_4088_1_2181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_569 (ec64359_4088_1_1952 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_569 ec64359_4088_1_50 (ec64359_4088_1_1952 q p P) (ec64359_4088_1_2143 q p P)

private theorem ec64359_4088_1_2182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_450 q p) ec64359_4088_1_1088 → @Eq Real (ec64359_4088_1_450 q p) (ec64359_4088_1_429 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1148 ec64359_4088_1_1088) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2010 q p P (ec64359_4088_1_429 q p) (ec64359_4088_1_450 q p) ec64359_4088_1_1148 ec64359_4088_1_1088 (ec64359_4088_1_2156 q p P)

private theorem ec64359_4088_1_2188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_563 (ec64359_4088_1_1980 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_563 ec64359_4088_1_50 (ec64359_4088_1_1980 q p P) (ec64359_4088_1_2146 q p P)

private theorem ec64359_4088_1_2190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_564 (ec64359_4088_1_1981 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_564 ec64359_4088_1_50 (ec64359_4088_1_1981 q p P) (ec64359_4088_1_2147 q p P)

private theorem ec64359_4088_1_2191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_570 (ec64359_4088_1_1982 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_570 ec64359_4088_1_50 (ec64359_4088_1_1982 q p P) (ec64359_4088_1_2149 q p P)

private theorem ec64359_4088_1_2192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_566 (ec64359_4088_1_1979 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_566 ec64359_4088_1_50 (ec64359_4088_1_1979 q p P) (ec64359_4088_1_2150 q p P)

private theorem ec64359_4088_1_2200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_567 (ec64359_4088_1_1983 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_567 ec64359_4088_1_50 (ec64359_4088_1_1983 q p P) (ec64359_4088_1_2148 q p P)

private theorem ec64359_4088_1_2204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_456 (ec64359_4088_1_1706 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_456 ec64359_4088_1_53 (ec64359_4088_1_1706 q p) (ec64359_4088_1_2175 q p P)

private theorem ec64359_4088_1_2206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1660 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) (Nat.add ec64359_4088_1_365 ec64359_4088_1_451) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_1826 q p P) (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1660 q p P) ec64359_4088_1_365 ec64359_4088_1_451 (ec64359_4088_1_1821 q p P ec64359_4088_1_145 (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1696 q p P) (ec64359_4088_1_1827 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_1826 q p P) (ec64359_4088_1_1196 q p P) (ec64359_4088_1_1594 q p P) ec64359_4088_1_274 ec64359_4088_1_313 (ec64359_4088_1_2132 q p P) (ec64359_4088_1_1823 q p P ec64359_4088_1_43 (ec64359_4088_1_1594 q p P) (ec64359_4088_1_1212 q p P) (ec64359_4088_1_2124 q p P)))

private theorem ec64359_4088_1_2207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1660 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1828 q p P) (Nat.add ec64359_4088_1_368 ec64359_4088_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_1828 q p P) (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1660 q p P) ec64359_4088_1_368 ec64359_4088_1_464 (ec64359_4088_1_1829 q p P ec64359_4088_1_128 (ec64359_4088_1_1667 q p P) (ec64359_4088_1_1697 q p P) (ec64359_4088_1_1825 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_1828 q p P) (ec64359_4088_1_1196 q p P) (ec64359_4088_1_1594 q p P) ec64359_4088_1_245 ec64359_4088_1_292 (ec64359_4088_1_1822 q p P (nat_lit 1) (ec64359_4088_1_1196 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec64359_4088_1_2129 q p P)) (ec64359_4088_1_1822 q p P ec64359_4088_1_32 (ec64359_4088_1_1594 q p P) (ec64359_4088_1_1215 q p P) (ec64359_4088_1_2123 q p P)))

private theorem ec64359_4088_1_2213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) (Nat.add ec64359_4088_1_365 ec64359_4088_1_451) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2206 q p P (ec64359_4088_1_1659 q p P)

private theorem ec64359_4088_1_2214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1828 q p P) (Nat.add ec64359_4088_1_368 ec64359_4088_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2207 q p P (ec64359_4088_1_1659 q p P)

private theorem ec64359_4088_1_2216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1828 q p P) (Nat.mul (Nat.succ (nat_lit 1)) ec64359_4088_1_610) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_1828 q p P) ec64359_4088_1_610 Bool.false (nat_lit 1) (ec64359_4088_1_2214 q p P)

private theorem ec64359_4088_1_2217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_435 (ec64359_4088_1_1687 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_435 ec64359_4088_1_56 (ec64359_4088_1_1687 q p) (ec64359_4088_1_2204 q p P)

private theorem ec64359_4088_1_2220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1828 q p P) ec64359_4088_1_489 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1828 q p P) (Nat.add ec64359_4088_1_634 ec64359_4088_1_489) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1833 q p P ec64359_4088_1_634 ec64359_4088_1_489 Bool.false Bool.true (ec64359_4088_1_2216 q p P)

private theorem ec64359_4088_1_2222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_553 (ec64359_4088_1_1943 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_553 ec64359_4088_1_56 (ec64359_4088_1_1943 q p P) (ec64359_4088_1_2180 q p P)

private theorem ec64359_4088_1_2224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_554 (ec64359_4088_1_1942 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_554 ec64359_4088_1_56 (ec64359_4088_1_1942 q p P) (ec64359_4088_1_2181 q p P)

private theorem ec64359_4088_1_2230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_450 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_577 ec64359_4088_1_413) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1880 q p P ec64359_4088_1_413 (ec64359_4088_1_450 q p) (ec64359_4088_1_1650 q p) (ec64359_4088_1_2217 q p P)

private theorem ec64359_4088_1_2231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_413 (ec64359_4088_1_1650 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_413 (ec64359_4088_1_450 q p) (ec64359_4088_1_1650 q p) (ec64359_4088_1_2217 q p P)

private theorem ec64359_4088_1_2232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1205 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_561 q p) (ec64359_4088_1_877 q p P)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add ec64359_4088_1_1039 ec64359_4088_1_1477) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1891 q p P (ec64359_4088_1_1205 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_561 q p) (ec64359_4088_1_877 q p P)) ec64359_4088_1_1039 ec64359_4088_1_1477 (ec64359_4088_1_1880 q p P ec64359_4088_1_544 (ec64359_4088_1_1205 q p P) (ec64359_4088_1_1776 q p) (ec64359_4088_1_2131 q p P)) (ec64359_4088_1_1887 q p P (ec64359_4088_1_561 q p) (ec64359_4088_1_877 q p P) ec64359_4088_1_1081 ec64359_4088_1_1093 (ec64359_4088_1_1884 q p P ec64359_4088_1_555 (ec64359_4088_1_561 q p) (ec64359_4088_1_1836 q p P) (ec64359_4088_1_2119 q p P)) (ec64359_4088_1_1884 q p P ec64359_4088_1_565 (ec64359_4088_1_877 q p P) (ec64359_4088_1_1847 q p P) (ec64359_4088_1_1882 q p P)))

private theorem ec64359_4088_1_2234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_558 (ec64359_4088_1_1970 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_558 (ec64359_4088_1_450 q p) (ec64359_4088_1_1970 q p P) (ec64359_4088_1_2188 q p P)

private theorem ec64359_4088_1_2235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_551 (ec64359_4088_1_1966 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_551 (ec64359_4088_1_450 q p) (ec64359_4088_1_1966 q p P) (ec64359_4088_1_2200 q p P)

private theorem ec64359_4088_1_2236 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_450 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_621 ec64359_4088_1_550) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2041 q p P ec64359_4088_1_550 (ec64359_4088_1_450 q p) (ec64359_4088_1_1969 q p P) (ec64359_4088_1_2190 q p P)

private theorem ec64359_4088_1_2237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_552 (ec64359_4088_1_1968 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_552 (ec64359_4088_1_450 q p) (ec64359_4088_1_1968 q p P) (ec64359_4088_1_2191 q p P)

private theorem ec64359_4088_1_2238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_450 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 ec64359_4088_1_552) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2042 q p P ec64359_4088_1_552 (ec64359_4088_1_450 q p) (ec64359_4088_1_1968 q p P) (ec64359_4088_1_2191 q p P)

private theorem ec64359_4088_1_2240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_450 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_625 ec64359_4088_1_551) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2040 q p P ec64359_4088_1_551 (ec64359_4088_1_450 q p) (ec64359_4088_1_1966 q p P) (ec64359_4088_1_2200 q p P)

private theorem ec64359_4088_1_2242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_450 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_557) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_557 (ec64359_4088_1_450 q p) (ec64359_4088_1_1967 q p P) (ec64359_4088_1_2192 q p P)

private theorem ec64359_4088_1_2244 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_450 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_622 ec64359_4088_1_558) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2049 q p P ec64359_4088_1_558 (ec64359_4088_1_450 q p) (ec64359_4088_1_1970 q p P) (ec64359_4088_1_2188 q p P)

private theorem ec64359_4088_1_2246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_557 (ec64359_4088_1_1967 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_557 (ec64359_4088_1_450 q p) (ec64359_4088_1_1967 q p P) (ec64359_4088_1_2192 q p P)

private theorem ec64359_4088_1_2247 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_550 (ec64359_4088_1_1969 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_550 (ec64359_4088_1_450 q p) (ec64359_4088_1_1969 q p P) (ec64359_4088_1_2190 q p P)

private theorem ec64359_4088_1_2249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_378 (ec64359_4088_1_1614 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_378 (ec64359_4088_1_524 q) (ec64359_4088_1_1614 q p) (ec64359_4088_1_2231 q p P)

private theorem ec64359_4088_1_2259 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_360 (ec64359_4088_1_1604 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_360 (ec64359_4088_1_72 q p) (ec64359_4088_1_1604 q p) (ec64359_4088_1_2249 q p P)

private theorem ec64359_4088_1_2263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_538 (ec64359_4088_1_1940 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_538 (ec64359_4088_1_450 q p) (ec64359_4088_1_1940 q p P) (ec64359_4088_1_2222 q p P)

private theorem ec64359_4088_1_2264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_450 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_626 ec64359_4088_1_542) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1994 q p P ec64359_4088_1_542 (ec64359_4088_1_450 q p) (ec64359_4088_1_1941 q p P) (ec64359_4088_1_2224 q p P)

private theorem ec64359_4088_1_2265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_450 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 ec64359_4088_1_538) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P ec64359_4088_1_538 (ec64359_4088_1_450 q p) (ec64359_4088_1_1940 q p P) (ec64359_4088_1_2222 q p P)

private theorem ec64359_4088_1_2266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_542 (ec64359_4088_1_1941 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_542 (ec64359_4088_1_450 q p) (ec64359_4088_1_1941 q p P) (ec64359_4088_1_2224 q p P)

private theorem ec64359_4088_1_2267 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_450 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_538) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_538 (ec64359_4088_1_450 q p) (ec64359_4088_1_1940 q p P) (ec64359_4088_1_2222 q p P)

private theorem ec64359_4088_1_2270 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1058 → @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_1110 ec64359_4088_1_1058) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2078 q p P (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1110 ec64359_4088_1_1058 (ec64359_4088_1_2236 q p P)

private theorem ec64359_4088_1_2271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1065 → @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1119 ec64359_4088_1_1065) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2061 q p P (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1119 ec64359_4088_1_1065 (ec64359_4088_1_2242 q p P)

private theorem ec64359_4088_1_2272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1051 → @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_1115 ec64359_4088_1_1051) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2091 q p P (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1115 ec64359_4088_1_1051 (ec64359_4088_1_2244 q p P)

private theorem ec64359_4088_1_2273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1044 → @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1118 ec64359_4088_1_1044) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2088 q p P (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1118 ec64359_4088_1_1044 (ec64359_4088_1_2238 q p P)

private theorem ec64359_4088_1_2274 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1038 → @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_1106 ec64359_4088_1_1038) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2062 q p P (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1106 ec64359_4088_1_1038 (ec64359_4088_1_2240 q p P)

private theorem ec64359_4088_1_2278 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_353 (ec64359_4088_1_1575 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_353 (ec64359_4088_1_104 q) (ec64359_4088_1_1575 q p) (ec64359_4088_1_2259 q p P)

private theorem ec64359_4088_1_2280 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (ec64359_4088_1_104 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_577 ec64359_4088_1_353) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1884 q p P ec64359_4088_1_353 (ec64359_4088_1_104 q) (ec64359_4088_1_1575 q p) (ec64359_4088_1_2259 q p P)

private theorem ec64359_4088_1_2283 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_539 (ec64359_4088_1_1962 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_539 ec64359_4088_1_56 (ec64359_4088_1_1962 q p P) (ec64359_4088_1_2246 q p P)

private theorem ec64359_4088_1_2284 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_541 (ec64359_4088_1_1961 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_541 ec64359_4088_1_56 (ec64359_4088_1_1961 q p P) (ec64359_4088_1_2234 q p P)

private theorem ec64359_4088_1_2287 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_540 (ec64359_4088_1_1960 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_540 ec64359_4088_1_56 (ec64359_4088_1_1960 q p P) (ec64359_4088_1_2247 q p P)

private theorem ec64359_4088_1_2289 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_543 (ec64359_4088_1_1958 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_543 ec64359_4088_1_56 (ec64359_4088_1_1958 q p P) (ec64359_4088_1_2237 q p P)

private theorem ec64359_4088_1_2293 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_545 (ec64359_4088_1_1959 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_545 ec64359_4088_1_56 (ec64359_4088_1_1959 q p P) (ec64359_4088_1_2235 q p P)

private theorem ec64359_4088_1_2302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_295 (ec64359_4088_1_1333 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_295 ec64359_4088_1_560 (ec64359_4088_1_1333 q p) (ec64359_4088_1_2278 q p P)

private theorem ec64359_4088_1_2304 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1018 → @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1098 ec64359_4088_1_1018) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2016 q p P (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1098 ec64359_4088_1_1018 (ec64359_4088_1_2265 q p P)

private theorem ec64359_4088_1_2305 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1008 → @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1097 ec64359_4088_1_1008) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2006 q p P (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) ec64359_4088_1_1097 ec64359_4088_1_1008 (ec64359_4088_1_2264 q p P)

private theorem ec64359_4088_1_2315 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_252 (ec64359_4088_1_1251 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_252 ec64359_4088_1_55 (ec64359_4088_1_1251 q p) (ec64359_4088_1_2302 q p P)

private theorem ec64359_4088_1_2318 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (ec64359_4088_1_613 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_531) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_531 (ec64359_4088_1_613 P) (ec64359_4088_1_1938 q p P) (ec64359_4088_1_2266 q p P)

private theorem ec64359_4088_1_2319 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_531 (ec64359_4088_1_1938 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_531 (ec64359_4088_1_613 P) (ec64359_4088_1_1938 q p P) (ec64359_4088_1_2266 q p P)

private theorem ec64359_4088_1_2320 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_536 (ec64359_4088_1_1939 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_536 (ec64359_4088_1_613 P) (ec64359_4088_1_1939 q p P) (ec64359_4088_1_2263 q p P)

private theorem ec64359_4088_1_2322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_613 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 ec64359_4088_1_536) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P ec64359_4088_1_536 (ec64359_4088_1_613 P) (ec64359_4088_1_1939 q p P) (ec64359_4088_1_2263 q p P)

private theorem ec64359_4088_1_2323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_613 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_626 ec64359_4088_1_531) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1994 q p P ec64359_4088_1_531 (ec64359_4088_1_613 P) (ec64359_4088_1_1938 q p P) (ec64359_4088_1_2266 q p P)

private theorem ec64359_4088_1_2331 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_206 (ec64359_4088_1_1135 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_206 (ec64359_4088_1_420 q p) (ec64359_4088_1_1135 q p) (ec64359_4088_1_2315 q p P)

private theorem ec64359_4088_1_2346 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_877 q p P) (ec64359_4088_1_104 q) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.add ec64359_4088_1_1092 ec64359_4088_1_811) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1889 q p P (ec64359_4088_1_877 q p P) (ec64359_4088_1_104 q) ec64359_4088_1_1092 ec64359_4088_1_811 (ec64359_4088_1_1880 q p P ec64359_4088_1_565 (ec64359_4088_1_877 q p P) (ec64359_4088_1_1847 q p P) (ec64359_4088_1_1882 q p P)) (ec64359_4088_1_2280 q p P)

private theorem ec64359_4088_1_2347 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_534 (ec64359_4088_1_1946 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_534 (ec64359_4088_1_419 q p) (ec64359_4088_1_1946 q p P) (ec64359_4088_1_2283 q p P)

private theorem ec64359_4088_1_2351 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_527 (ec64359_4088_1_1950 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_527 (ec64359_4088_1_419 q p) (ec64359_4088_1_1950 q p P) (ec64359_4088_1_2287 q p P)

private theorem ec64359_4088_1_2353 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_528 (ec64359_4088_1_1947 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_528 (ec64359_4088_1_419 q p) (ec64359_4088_1_1947 q p P) (ec64359_4088_1_2284 q p P)

private theorem ec64359_4088_1_2355 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_535 (ec64359_4088_1_1948 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_535 (ec64359_4088_1_419 q p) (ec64359_4088_1_1948 q p P) (ec64359_4088_1_2293 q p P)

private theorem ec64359_4088_1_2357 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_526 (ec64359_4088_1_1949 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_526 (ec64359_4088_1_419 q p) (ec64359_4088_1_1949 q p P) (ec64359_4088_1_2289 q p P)

private theorem ec64359_4088_1_2365 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_135 (ec64359_4088_1_945 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_135 (ec64359_4088_1_156 q p) (ec64359_4088_1_945 q p) (ec64359_4088_1_2331 q p P)

private theorem ec64359_4088_1_2367 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_418 q p) ec64359_4088_1_954 → @LE.le Real Real.instLE (ec64359_4088_1_613 P) (ec64359_4088_1_418 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1080 ec64359_4088_1_954) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2002 q p P (ec64359_4088_1_613 P) (ec64359_4088_1_418 q p) ec64359_4088_1_1080 ec64359_4088_1_954 (ec64359_4088_1_2322 q p P)

private theorem ec64359_4088_1_2368 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (ec64359_4088_1_418 q p) ec64359_4088_1_957 → @LE.le Real Real.instLE (ec64359_4088_1_613 P) (ec64359_4088_1_418 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1083 ec64359_4088_1_957) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2017 q p P (ec64359_4088_1_613 P) (ec64359_4088_1_418 q p) ec64359_4088_1_1083 ec64359_4088_1_957 (ec64359_4088_1_2323 q p P)

private theorem ec64359_4088_1_2370 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) ec64359_4088_1_85 ec64359_4088_1_559 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1883 q p P ec64359_4088_1_85 (ec64359_4088_1_458 q p) ec64359_4088_1_559 (ec64359_4088_1_2365 q p P)

private theorem ec64359_4088_1_2380 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_508 (ec64359_4088_1_1936 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_508 (ec64359_4088_1_419 q p) (ec64359_4088_1_1936 q p P) (ec64359_4088_1_2320 q p P)

private theorem ec64359_4088_1_2383 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_506 (ec64359_4088_1_1937 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_506 (ec64359_4088_1_419 q p) (ec64359_4088_1_1937 q p P) (ec64359_4088_1_2319 q p P)

private theorem ec64359_4088_1_2385 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) ec64359_4088_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_577 ec64359_4088_1_9) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1884 q p P ec64359_4088_1_9 ec64359_4088_1_403 ec64359_4088_1_260 (ec64359_4088_1_2370 q p P)

private theorem ec64359_4088_1_2391 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec64359_4088_1_403) (Nat.mul (nat_lit 1) ec64359_4088_1_618) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1890 q p P ec64359_4088_1_403 ec64359_4088_1_618 (nat_lit 1) (ec64359_4088_1_2385 q p P)

private theorem ec64359_4088_1_2396 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1669 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_622 ec64359_4088_1_517) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2049 q p P ec64359_4088_1_517 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1931 q p P) (ec64359_4088_1_2353 q p P)

private theorem ec64359_4088_1_2397 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_517 (ec64359_4088_1_1931 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_517 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1931 q p P) (ec64359_4088_1_2353 q p P)

private theorem ec64359_4088_1_2398 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1669 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_625 ec64359_4088_1_509) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2040 q p P ec64359_4088_1_509 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1932 q p P) (ec64359_4088_1_2355 q p P)

private theorem ec64359_4088_1_2399 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_512 (ec64359_4088_1_1929 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_512 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1929 q p P) (ec64359_4088_1_2351 q p P)

private theorem ec64359_4088_1_2400 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (ec64359_4088_1_1669 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 ec64359_4088_1_518) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P ec64359_4088_1_518 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1928 q p P) (ec64359_4088_1_2347 q p P)

private theorem ec64359_4088_1_2401 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1669 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 ec64359_4088_1_510) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2042 q p P ec64359_4088_1_510 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1930 q p P) (ec64359_4088_1_2357 q p P)

private theorem ec64359_4088_1_2402 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (ec64359_4088_1_1669 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 ec64359_4088_1_510) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2055 q p P ec64359_4088_1_510 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1930 q p P) (ec64359_4088_1_2357 q p P)

private theorem ec64359_4088_1_2403 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (ec64359_4088_1_1669 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_621 ec64359_4088_1_512) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2048 q p P ec64359_4088_1_512 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1929 q p P) (ec64359_4088_1_2351 q p P)

private theorem ec64359_4088_1_2404 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1669 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_518) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_518 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1928 q p P) (ec64359_4088_1_2347 q p P)

private theorem ec64359_4088_1_2405 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_510 (ec64359_4088_1_1930 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_510 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1930 q p P) (ec64359_4088_1_2357 q p P)

private theorem ec64359_4088_1_2406 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1669 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_621 ec64359_4088_1_512) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2041 q p P ec64359_4088_1_512 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1929 q p P) (ec64359_4088_1_2351 q p P)

private theorem ec64359_4088_1_2407 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_509 (ec64359_4088_1_1932 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_509 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1932 q p P) (ec64359_4088_1_2355 q p P)

private theorem ec64359_4088_1_2408 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (ec64359_4088_1_1669 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_625 ec64359_4088_1_509) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2047 q p P ec64359_4088_1_509 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1932 q p P) (ec64359_4088_1_2355 q p P)

private theorem ec64359_4088_1_2409 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (ec64359_4088_1_1669 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_622 ec64359_4088_1_517) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2038 q p P ec64359_4088_1_517 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1931 q p P) (ec64359_4088_1_2353 q p P)

private theorem ec64359_4088_1_2410 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_518 (ec64359_4088_1_1928 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_518 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1928 q p P) (ec64359_4088_1_2347 q p P)

private theorem ec64359_4088_1_2419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_498 (ec64359_4088_1_1902 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_498 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1902 q p P) (ec64359_4088_1_2383 q p P)

private theorem ec64359_4088_1_2420 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_1669 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_491) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_491 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1901 q p P) (ec64359_4088_1_2380 q p P)

private theorem ec64359_4088_1_2421 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_491 (ec64359_4088_1_1901 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_491 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1901 q p P) (ec64359_4088_1_2380 q p P)

private theorem ec64359_4088_1_2422 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1669 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_626 ec64359_4088_1_498) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1994 q p P ec64359_4088_1_498 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1902 q p P) (ec64359_4088_1_2383 q p P)

private theorem ec64359_4088_1_2423 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1669 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 ec64359_4088_1_491) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P ec64359_4088_1_491 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1901 q p P) (ec64359_4088_1_2380 q p P)

private theorem ec64359_4088_1_2424 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (ec64359_4088_1_1669 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_498) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_498 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1902 q p P) (ec64359_4088_1_2383 q p P)

private theorem ec64359_4088_1_2429 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (ec64359_4088_1_1596 q p P) ec64359_4088_1_706 → @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1596 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1055 ec64359_4088_1_706) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2072 q p P (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1596 q p P) ec64359_4088_1_1055 ec64359_4088_1_706 (ec64359_4088_1_2401 q p P)

private theorem ec64359_4088_1_2430 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (ec64359_4088_1_1596 q p P) ec64359_4088_1_711 → @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1596 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_1045 ec64359_4088_1_711) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2065 q p P (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1596 q p P) ec64359_4088_1_1045 ec64359_4088_1_711 (ec64359_4088_1_2396 q p P)

private theorem ec64359_4088_1_2431 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (ec64359_4088_1_1613 q p P) ec64359_4088_1_1231 → @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1613 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_1047 ec64359_4088_1_1231) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2060 q p P (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1613 q p P) ec64359_4088_1_1047 ec64359_4088_1_1231 (ec64359_4088_1_2398 q p P)

private theorem ec64359_4088_1_2432 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (ec64359_4088_1_1613 q p P) ec64359_4088_1_1229 → @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1613 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_1050 ec64359_4088_1_1229) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2076 q p P (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1613 q p P) ec64359_4088_1_1050 ec64359_4088_1_1229 (ec64359_4088_1_2406 q p P)

private theorem ec64359_4088_1_2433 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (ec64359_4088_1_1613 q p P) ec64359_4088_1_1230 → @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1613 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1064 ec64359_4088_1_1230) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2064 q p P (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1613 q p P) ec64359_4088_1_1064 ec64359_4088_1_1230 (ec64359_4088_1_2404 q p P)

private theorem ec64359_4088_1_2441 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_496 (ec64359_4088_1_1922 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_496 (ec64359_4088_1_72 q p) (ec64359_4088_1_1922 q p P) (ec64359_4088_1_2410 q p P)

private theorem ec64359_4088_1_2442 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_497 (ec64359_4088_1_1925 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_497 (ec64359_4088_1_72 q p) (ec64359_4088_1_1925 q p P) (ec64359_4088_1_2399 q p P)

private theorem ec64359_4088_1_2443 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (ec64359_4088_1_72 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_622 ec64359_4088_1_486) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2038 q p P ec64359_4088_1_486 (ec64359_4088_1_72 q p) (ec64359_4088_1_1926 q p P) (ec64359_4088_1_2397 q p P)

private theorem ec64359_4088_1_2447 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_484 (ec64359_4088_1_1923 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_484 (ec64359_4088_1_72 q p) (ec64359_4088_1_1923 q p P) (ec64359_4088_1_2405 q p P)

private theorem ec64359_4088_1_2449 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_488 (ec64359_4088_1_1924 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_488 (ec64359_4088_1_72 q p) (ec64359_4088_1_1924 q p P) (ec64359_4088_1_2407 q p P)

private theorem ec64359_4088_1_2450 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (ec64359_4088_1_72 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 ec64359_4088_1_496) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P ec64359_4088_1_496 (ec64359_4088_1_72 q p) (ec64359_4088_1_1922 q p P) (ec64359_4088_1_2410 q p P)

private theorem ec64359_4088_1_2451 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (ec64359_4088_1_72 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_625 ec64359_4088_1_488) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2047 q p P ec64359_4088_1_488 (ec64359_4088_1_72 q p) (ec64359_4088_1_1924 q p P) (ec64359_4088_1_2407 q p P)

private theorem ec64359_4088_1_2453 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_486 (ec64359_4088_1_1926 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_486 (ec64359_4088_1_72 q p) (ec64359_4088_1_1926 q p P) (ec64359_4088_1_2397 q p P)

private theorem ec64359_4088_1_2454 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (ec64359_4088_1_72 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 ec64359_4088_1_484) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2055 q p P ec64359_4088_1_484 (ec64359_4088_1_72 q p) (ec64359_4088_1_1923 q p P) (ec64359_4088_1_2405 q p P)

private theorem ec64359_4088_1_2455 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (ec64359_4088_1_72 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_621 ec64359_4088_1_497) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2048 q p P ec64359_4088_1_497 (ec64359_4088_1_72 q p) (ec64359_4088_1_1925 q p P) (ec64359_4088_1_2399 q p P)

private theorem ec64359_4088_1_2461 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_1596 q p P) ec64359_4088_1_668 → @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1596 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1010 ec64359_4088_1_668) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2002 q p P (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1596 q p P) ec64359_4088_1_1010 ec64359_4088_1_668 (ec64359_4088_1_2423 q p P)

private theorem ec64359_4088_1_2462 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (ec64359_4088_1_1613 q p P) ec64359_4088_1_1211 → @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1613 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1021 ec64359_4088_1_1211) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2017 q p P (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1613 q p P) ec64359_4088_1_1021 ec64359_4088_1_1211 (ec64359_4088_1_2422 q p P)

private theorem ec64359_4088_1_2463 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_469 (ec64359_4088_1_1879 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_469 (ec64359_4088_1_72 q p) (ec64359_4088_1_1879 q p P) (ec64359_4088_1_2419 q p P)

private theorem ec64359_4088_1_2464 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_72 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_475) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_475 (ec64359_4088_1_72 q p) (ec64359_4088_1_1878 q p P) (ec64359_4088_1_2421 q p P)

private theorem ec64359_4088_1_2468 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_475 (ec64359_4088_1_1878 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_475 (ec64359_4088_1_72 q p) (ec64359_4088_1_1878 q p P) (ec64359_4088_1_2421 q p P)

private theorem ec64359_4088_1_2472 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_450 q p) (ec64359_4088_1_429 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1148 ec64359_4088_1_1088) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2182 q p P (ec64359_4088_1_2267 q p P)

private theorem ec64359_4088_1_2475 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1148 ec64359_4088_1_1088) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2472 q p P (ec64359_4088_1_425 q p)

private theorem ec64359_4088_1_2503 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_4088_1_72 q p)) (Nat.mul (nat_lit 2) ec64359_4088_1_987) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2026 q p P (nat_lit 2) (ec64359_4088_1_2464 q p P)

private theorem ec64359_4088_1_2507 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ (nat_lit 63)) ec64359_4088_1_1513) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2018 q p P ec64359_4088_1_1513 Bool.false (nat_lit 63) (ec64359_4088_1_2475 q p P)

private theorem ec64359_4088_1_2510 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_471) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_471 ec64359_4088_1_560 (ec64359_4088_1_1916 q p P) (ec64359_4088_1_2441 q p P)

private theorem ec64359_4088_1_2511 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_467 (ec64359_4088_1_1918 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_467 ec64359_4088_1_560 (ec64359_4088_1_1918 q p P) (ec64359_4088_1_2453 q p P)

private theorem ec64359_4088_1_2515 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 ec64359_4088_1_480) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2042 q p P ec64359_4088_1_480 ec64359_4088_1_560 (ec64359_4088_1_1917 q p P) (ec64359_4088_1_2447 q p P)

private theorem ec64359_4088_1_2516 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_622 ec64359_4088_1_467) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2049 q p P ec64359_4088_1_467 ec64359_4088_1_560 (ec64359_4088_1_1918 q p P) (ec64359_4088_1_2453 q p P)

private theorem ec64359_4088_1_2517 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_625 ec64359_4088_1_479) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2040 q p P ec64359_4088_1_479 ec64359_4088_1_560 (ec64359_4088_1_1920 q p P) (ec64359_4088_1_2449 q p P)

private theorem ec64359_4088_1_2519 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_479 (ec64359_4088_1_1920 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_479 ec64359_4088_1_560 (ec64359_4088_1_1920 q p P) (ec64359_4088_1_2449 q p P)

private theorem ec64359_4088_1_2520 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_471 (ec64359_4088_1_1916 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_471 ec64359_4088_1_560 (ec64359_4088_1_1916 q p P) (ec64359_4088_1_2441 q p P)

private theorem ec64359_4088_1_2521 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_476 (ec64359_4088_1_1919 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_476 ec64359_4088_1_560 (ec64359_4088_1_1919 q p P) (ec64359_4088_1_2442 q p P)

private theorem ec64359_4088_1_2522 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_621 ec64359_4088_1_476) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2041 q p P ec64359_4088_1_476 ec64359_4088_1_560 (ec64359_4088_1_1919 q p P) (ec64359_4088_1_2442 q p P)

private theorem ec64359_4088_1_2523 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_480 (ec64359_4088_1_1917 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_480 ec64359_4088_1_560 (ec64359_4088_1_1917 q p P) (ec64359_4088_1_2447 q p P)

private theorem ec64359_4088_1_2525 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (ec64359_4088_1_418 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_455) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_455 (ec64359_4088_1_418 q p) (ec64359_4088_1_1859 q p P) (ec64359_4088_1_2463 q p P)

private theorem ec64359_4088_1_2526 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_418 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 ec64359_4088_1_461) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P ec64359_4088_1_461 (ec64359_4088_1_418 q p) (ec64359_4088_1_1860 q p P) (ec64359_4088_1_2468 q p P)

private theorem ec64359_4088_1_2527 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_461 (ec64359_4088_1_1860 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_461 (ec64359_4088_1_418 q p) (ec64359_4088_1_1860 q p P) (ec64359_4088_1_2468 q p P)

private theorem ec64359_4088_1_2528 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_455 (ec64359_4088_1_1859 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_455 (ec64359_4088_1_418 q p) (ec64359_4088_1_1859 q p P) (ec64359_4088_1_2463 q p P)

private theorem ec64359_4088_1_2530 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_418 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_461) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_461 (ec64359_4088_1_418 q p) (ec64359_4088_1_1860 q p P) (ec64359_4088_1_2468 q p P)

private theorem ec64359_4088_1_2533 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1881 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1205 q p P) ec64359_4088_1_434) (Nat.add ec64359_4088_1_1040 ec64359_4088_1_650) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1887 q p P (ec64359_4088_1_1205 q p P) ec64359_4088_1_434 ec64359_4088_1_1040 ec64359_4088_1_650 (ec64359_4088_1_1884 q p P ec64359_4088_1_544 (ec64359_4088_1_1205 q p P) (ec64359_4088_1_1776 q p) (ec64359_4088_1_2131 q p P)) (ec64359_4088_1_2391 q p P)

private theorem ec64359_4088_1_2553 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (ec64359_4088_1_72 q p) ec64359_4088_1_999 → @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_977 ec64359_4088_1_999) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2060 q p P ec64359_4088_1_560 (ec64359_4088_1_72 q p) ec64359_4088_1_977 ec64359_4088_1_999 (ec64359_4088_1_2517 q p P)

private theorem ec64359_4088_1_2554 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (ec64359_4088_1_72 q p) ec64359_4088_1_1027 → @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_975 ec64359_4088_1_1027) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2064 q p P ec64359_4088_1_560 (ec64359_4088_1_72 q p) ec64359_4088_1_975 ec64359_4088_1_1027 (ec64359_4088_1_2510 q p P)

private theorem ec64359_4088_1_2555 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (ec64359_4088_1_72 q p) ec64359_4088_1_1024 → @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_976 ec64359_4088_1_1024) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2072 q p P ec64359_4088_1_560 (ec64359_4088_1_72 q p) ec64359_4088_1_976 ec64359_4088_1_1024 (ec64359_4088_1_2515 q p P)

private theorem ec64359_4088_1_2556 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (ec64359_4088_1_72 q p) ec64359_4088_1_1016 → @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_985 ec64359_4088_1_1016) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2065 q p P ec64359_4088_1_560 (ec64359_4088_1_72 q p) ec64359_4088_1_985 ec64359_4088_1_1016 (ec64359_4088_1_2516 q p P)

private theorem ec64359_4088_1_2557 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (ec64359_4088_1_72 q p) ec64359_4088_1_1006 → @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_982 ec64359_4088_1_1006) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2076 q p P ec64359_4088_1_560 (ec64359_4088_1_72 q p) ec64359_4088_1_982 ec64359_4088_1_1006 (ec64359_4088_1_2522 q p P)

private theorem ec64359_4088_1_2559 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_141 q p) ec64359_4088_1_1007 → @Eq Real (ec64359_4088_1_418 q p) (ec64359_4088_1_141 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_962 ec64359_4088_1_1007) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2013 q p P (ec64359_4088_1_418 q p) (ec64359_4088_1_141 q p) ec64359_4088_1_962 ec64359_4088_1_1007 (ec64359_4088_1_2526 q p P)

private theorem ec64359_4088_1_2562 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_439 (ec64359_4088_1_1850 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_439 ec64359_4088_1_560 (ec64359_4088_1_1850 q p P) (ec64359_4088_1_2527 q p P)

private theorem ec64359_4088_1_2565 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_442 (ec64359_4088_1_1849 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_442 ec64359_4088_1_560 (ec64359_4088_1_1849 q p P) (ec64359_4088_1_2528 q p P)

private theorem ec64359_4088_1_2569 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_463 (ec64359_4088_1_1915 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_463 ec64359_4088_1_55 (ec64359_4088_1_1915 q p P) (ec64359_4088_1_2521 q p P)

private theorem ec64359_4088_1_2570 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_447 (ec64359_4088_1_1911 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_447 ec64359_4088_1_55 (ec64359_4088_1_1911 q p P) (ec64359_4088_1_2511 q p P)

private theorem ec64359_4088_1_2571 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_453 (ec64359_4088_1_1912 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_453 ec64359_4088_1_55 (ec64359_4088_1_1912 q p P) (ec64359_4088_1_2523 q p P)

private theorem ec64359_4088_1_2578 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_459 (ec64359_4088_1_1914 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_459 ec64359_4088_1_55 (ec64359_4088_1_1914 q p P) (ec64359_4088_1_2520 q p P)

private theorem ec64359_4088_1_2580 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_448 (ec64359_4088_1_1913 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_448 ec64359_4088_1_55 (ec64359_4088_1_1913 q p P) (ec64359_4088_1_2519 q p P)

private theorem ec64359_4088_1_2598 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_450 q p)) (ec64359_4088_1_589 ec64359_4088_1_413) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 95216) ec64359_4088_1_577 (Nat.add (Nat.add ec64359_4088_1_1935 ec64359_4088_1_1973) (Nat.mul (Nat.succ n) (Nat.add (ec64359_4088_1_589 ec64359_4088_1_413) (Nat.add ec64359_4088_1_1040 ec64359_4088_1_650))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (Nat.add ec64359_4088_1_1935 ec64359_4088_1_1973) Bool.true → @LT.lt Real Real.instLT (ec64359_4088_1_1299 q p P) (ec64359_4088_1_450 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P) (Nat.add ec64359_4088_1_1935 ec64359_4088_1_1973) (ec64359_4088_1_1299 q p P) (ec64359_4088_1_450 q p) (Nat.add ec64359_4088_1_1040 ec64359_4088_1_650) (ec64359_4088_1_589 ec64359_4088_1_413) (ec64359_4088_1_2533 q p P)

private theorem ec64359_4088_1_2600 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_406 (ec64359_4088_1_1845 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_406 ec64359_4088_1_55 (ec64359_4088_1_1845 q p P) (ec64359_4088_1_2565 q p P)

private theorem ec64359_4088_1_2604 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_411 (ec64359_4088_1_1846 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_411 ec64359_4088_1_55 (ec64359_4088_1_1846 q p P) (ec64359_4088_1_2562 q p P)

private theorem ec64359_4088_1_2609 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_938 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_622 ec64359_4088_1_426) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2049 q p P ec64359_4088_1_426 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1897 q p P) (ec64359_4088_1_2570 q p P)

private theorem ec64359_4088_1_2610 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_431 (ec64359_4088_1_1895 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_431 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1895 q p P) (ec64359_4088_1_2571 q p P)

private theorem ec64359_4088_1_2611 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_427 (ec64359_4088_1_1898 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_427 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1898 q p P) (ec64359_4088_1_2580 q p P)

private theorem ec64359_4088_1_2613 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (ec64359_4088_1_938 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_622 ec64359_4088_1_426) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2038 q p P ec64359_4088_1_426 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1897 q p P) (ec64359_4088_1_2570 q p P)

private theorem ec64359_4088_1_2614 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (ec64359_4088_1_938 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 ec64359_4088_1_431) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2055 q p P ec64359_4088_1_431 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1895 q p P) (ec64359_4088_1_2571 q p P)

private theorem ec64359_4088_1_2615 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (ec64359_4088_1_938 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_625 ec64359_4088_1_427) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2047 q p P ec64359_4088_1_427 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1898 q p P) (ec64359_4088_1_2580 q p P)

private theorem ec64359_4088_1_2617 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (ec64359_4088_1_938 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 ec64359_4088_1_440) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P ec64359_4088_1_440 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1894 q p P) (ec64359_4088_1_2578 q p P)

private theorem ec64359_4088_1_2618 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (ec64359_4088_1_938 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_621 ec64359_4088_1_433) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2048 q p P ec64359_4088_1_433 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1896 q p P) (ec64359_4088_1_2569 q p P)

private theorem ec64359_4088_1_2619 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_440 (ec64359_4088_1_1894 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_440 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1894 q p P) (ec64359_4088_1_2578 q p P)

private theorem ec64359_4088_1_2620 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_938 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_621 ec64359_4088_1_433) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2041 q p P ec64359_4088_1_433 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1896 q p P) (ec64359_4088_1_2569 q p P)

private theorem ec64359_4088_1_2621 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_433 (ec64359_4088_1_1896 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_433 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1896 q p P) (ec64359_4088_1_2569 q p P)

private theorem ec64359_4088_1_2622 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_426 (ec64359_4088_1_1897 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_426 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1897 q p P) (ec64359_4088_1_2570 q p P)

private theorem ec64359_4088_1_2637 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_392 (ec64359_4088_1_1838 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_392 (ec64359_4088_1_664 q p) (ec64359_4088_1_1838 q p P) (ec64359_4088_1_2600 q p P)

private theorem ec64359_4088_1_2639 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (ec64359_4088_1_664 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_392) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_392 (ec64359_4088_1_664 q p) (ec64359_4088_1_1838 q p P) (ec64359_4088_1_2600 q p P)

private theorem ec64359_4088_1_2642 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_379 (ec64359_4088_1_1837 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_379 (ec64359_4088_1_664 q p) (ec64359_4088_1_1837 q p P) (ec64359_4088_1_2604 q p P)

private theorem ec64359_4088_1_2649 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_408 (ec64359_4088_1_1872 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_408 (ec64359_4088_1_420 q p) (ec64359_4088_1_1872 q p P) (ec64359_4088_1_2621 q p P)

private theorem ec64359_4088_1_2650 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_405 (ec64359_4088_1_1868 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_405 (ec64359_4088_1_420 q p) (ec64359_4088_1_1868 q p P) (ec64359_4088_1_2619 q p P)

private theorem ec64359_4088_1_2651 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_412 (ec64359_4088_1_1870 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_412 (ec64359_4088_1_420 q p) (ec64359_4088_1_1870 q p P) (ec64359_4088_1_2622 q p P)

private theorem ec64359_4088_1_2655 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_409 (ec64359_4088_1_1869 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_409 (ec64359_4088_1_420 q p) (ec64359_4088_1_1869 q p P) (ec64359_4088_1_2610 q p P)

private theorem ec64359_4088_1_2656 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_404 (ec64359_4088_1_1871 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_404 (ec64359_4088_1_420 q p) (ec64359_4088_1_1871 q p P) (ec64359_4088_1_2611 q p P)

private theorem ec64359_4088_1_2670 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (ec64359_4088_1_613 P) ec64359_4088_1_1070 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_664 q p) (ec64359_4088_1_613 P)) (Nat.add ec64359_4088_1_900 ec64359_4088_1_1070) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2011 q p P (ec64359_4088_1_664 q p) (ec64359_4088_1_613 P) ec64359_4088_1_900 ec64359_4088_1_1070 (ec64359_4088_1_2639 q p P)

private theorem ec64359_4088_1_2693 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (ec64359_4088_1_1183 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_357) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_357 (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1785 q p P) (ec64359_4088_1_2637 q p P)

private theorem ec64359_4088_1_2694 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1183 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_626 ec64359_4088_1_357) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1994 q p P ec64359_4088_1_357 (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1785 q p P) (ec64359_4088_1_2637 q p P)

private theorem ec64359_4088_1_2695 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_357 (ec64359_4088_1_1785 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_357 (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1785 q p P) (ec64359_4088_1_2637 q p P)

private theorem ec64359_4088_1_2696 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_367 (ec64359_4088_1_1784 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_367 (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1784 q p P) (ec64359_4088_1_2642 q p P)

private theorem ec64359_4088_1_2697 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_1183 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_367) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_367 (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1784 q p P) (ec64359_4088_1_2642 q p P)

private theorem ec64359_4088_1_2703 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_381 (ec64359_4088_1_1854 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_381 (ec64359_4088_1_595 P) (ec64359_4088_1_1854 q p P) (ec64359_4088_1_2656 q p P)

private theorem ec64359_4088_1_2704 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_622 ec64359_4088_1_376) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2049 q p P ec64359_4088_1_376 (ec64359_4088_1_595 P) (ec64359_4088_1_1853 q p P) (ec64359_4088_1_2651 q p P)

private theorem ec64359_4088_1_2705 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_376 (ec64359_4088_1_1853 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_376 (ec64359_4088_1_595 P) (ec64359_4088_1_1853 q p P) (ec64359_4088_1_2651 q p P)

private theorem ec64359_4088_1_2707 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_387 (ec64359_4088_1_1855 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_387 (ec64359_4088_1_595 P) (ec64359_4088_1_1855 q p P) (ec64359_4088_1_2649 q p P)

private theorem ec64359_4088_1_2708 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_377 (ec64359_4088_1_1851 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_377 (ec64359_4088_1_595 P) (ec64359_4088_1_1851 q p P) (ec64359_4088_1_2655 q p P)

private theorem ec64359_4088_1_2709 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 ec64359_4088_1_377) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2042 q p P ec64359_4088_1_377 (ec64359_4088_1_595 P) (ec64359_4088_1_1851 q p P) (ec64359_4088_1_2655 q p P)

private theorem ec64359_4088_1_2710 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_382 (ec64359_4088_1_1852 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_382 (ec64359_4088_1_595 P) (ec64359_4088_1_1852 q p P) (ec64359_4088_1_2650 q p P)

private theorem ec64359_4088_1_2711 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_382) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_382 (ec64359_4088_1_595 P) (ec64359_4088_1_1852 q p P) (ec64359_4088_1_2650 q p P)

private theorem ec64359_4088_1_2713 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_625 ec64359_4088_1_381) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2040 q p P ec64359_4088_1_381 (ec64359_4088_1_595 P) (ec64359_4088_1_1854 q p P) (ec64359_4088_1_2656 q p P)

private theorem ec64359_4088_1_2714 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_621 ec64359_4088_1_387) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2041 q p P ec64359_4088_1_387 (ec64359_4088_1_595 P) (ec64359_4088_1_1855 q p P) (ec64359_4088_1_2649 q p P)

private theorem ec64359_4088_1_2721 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) ec64359_4088_1_434 ec64359_4088_1_815 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1183 q p P) ec64359_4088_1_434) (Nat.add ec64359_4088_1_881 ec64359_4088_1_815) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2011 q p P (ec64359_4088_1_1183 q p P) ec64359_4088_1_434 ec64359_4088_1_881 ec64359_4088_1_815 (ec64359_4088_1_2693 q p P)

private theorem ec64359_4088_1_2722 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) ec64359_4088_1_434 ec64359_4088_1_790 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1183 q p P) ec64359_4088_1_434) (Nat.add ec64359_4088_1_886 ec64359_4088_1_790) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2012 q p P (ec64359_4088_1_1183 q p P) ec64359_4088_1_434 ec64359_4088_1_886 ec64359_4088_1_790 (ec64359_4088_1_2697 q p P)

private theorem ec64359_4088_1_2728 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (ec64359_4088_1_1180 q p P) ec64359_4088_1_1373 → @Eq Real (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1180 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_884 ec64359_4088_1_1373) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2003 q p P (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1180 q p P) ec64359_4088_1_884 ec64359_4088_1_1373 (ec64359_4088_1_2694 q p P)

private theorem ec64359_4088_1_2730 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_350 (ec64359_4088_1_1774 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_350 (ec64359_4088_1_420 q p) (ec64359_4088_1_1774 q p P) (ec64359_4088_1_2696 q p P)

private theorem ec64359_4088_1_2732 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_347 (ec64359_4088_1_1775 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_347 (ec64359_4088_1_420 q p) (ec64359_4088_1_1775 q p P) (ec64359_4088_1_2695 q p P)

private theorem ec64359_4088_1_2736 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_1106 ec64359_4088_1_1038) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2274 q p P (ec64359_4088_1_2408 q p P)

private theorem ec64359_4088_1_2737 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_1110 ec64359_4088_1_1058) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2270 q p P (ec64359_4088_1_2403 q p P)

private theorem ec64359_4088_1_2738 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1118 ec64359_4088_1_1044) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2273 q p P (ec64359_4088_1_2402 q p P)

private theorem ec64359_4088_1_2739 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_1115 ec64359_4088_1_1051) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2272 q p P (ec64359_4088_1_2409 q p P)

private theorem ec64359_4088_1_2740 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1119 ec64359_4088_1_1065) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2271 q p P (ec64359_4088_1_2400 q p P)

private theorem ec64359_4088_1_2741 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1276723224) ec64359_4088_1_622 (Nat.add (Nat.add ec64359_4088_1_1953 ec64359_4088_1_2027) (Nat.mul (Nat.succ n) (Nat.add (ec64359_4088_1_639 ec64359_4088_1_426) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (Nat.add ec64359_4088_1_1953 ec64359_4088_1_2027) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_938 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) (Nat.add ec64359_4088_1_1953 ec64359_4088_1_2027) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_938 q p P) (nat_lit 0) (ec64359_4088_1_639 ec64359_4088_1_426) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_2035 q p P)) (ec64359_4088_1_2609 q p P)

private theorem ec64359_4088_1_2742 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1276723224) ec64359_4088_1_622 (Nat.add (Nat.add ec64359_4088_1_1953 ec64359_4088_1_2027) (Nat.mul (Nat.succ (nat_lit 2)) (Nat.add (ec64359_4088_1_639 ec64359_4088_1_426) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (Nat.add ec64359_4088_1_1953 ec64359_4088_1_2027) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_938 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2741 q p P (nat_lit 2)

private theorem ec64359_4088_1_2743 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (Nat.add ec64359_4088_1_1953 ec64359_4088_1_2027) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_938 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2742 q p P (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_2744 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1276461080) ec64359_4088_1_621 (Nat.add (Nat.add ec64359_4088_1_1954 ec64359_4088_1_2104) (Nat.mul (Nat.succ n) (Nat.add (ec64359_4088_1_640 ec64359_4088_1_433) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (Nat.add ec64359_4088_1_1954 ec64359_4088_1_2104) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_938 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) (Nat.add ec64359_4088_1_1954 ec64359_4088_1_2104) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_938 q p P) (nat_lit 0) (ec64359_4088_1_640 ec64359_4088_1_433) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_2046 q p P)) (ec64359_4088_1_2620 q p P)

private theorem ec64359_4088_1_2745 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1276461080) ec64359_4088_1_621 (Nat.add (Nat.add ec64359_4088_1_1954 ec64359_4088_1_2104) (Nat.mul (Nat.succ (nat_lit 2)) (Nat.add (ec64359_4088_1_640 ec64359_4088_1_433) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (Nat.add ec64359_4088_1_1954 ec64359_4088_1_2104) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_938 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2744 q p P (nat_lit 2)

private theorem ec64359_4088_1_2746 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (Nat.add ec64359_4088_1_1954 ec64359_4088_1_2104) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_938 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2745 q p P (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_2747 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (ec64359_4088_1_938 q p P) ec64359_4088_1_946 → @LE.le Real Real.instLE (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_896 ec64359_4088_1_946) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2072 q p P (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) ec64359_4088_1_896 ec64359_4088_1_946 (ec64359_4088_1_2709 q p P)

private theorem ec64359_4088_1_2748 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (ec64359_4088_1_938 q p P) ec64359_4088_1_929 → @LE.le Real Real.instLE (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_893 ec64359_4088_1_929) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2076 q p P (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) ec64359_4088_1_893 ec64359_4088_1_929 (ec64359_4088_1_2714 q p P)

private theorem ec64359_4088_1_2749 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (ec64359_4088_1_938 q p P) ec64359_4088_1_935 → @LE.le Real Real.instLE (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_899 ec64359_4088_1_935) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2060 q p P (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) ec64359_4088_1_899 ec64359_4088_1_935 (ec64359_4088_1_2713 q p P)

private theorem ec64359_4088_1_2750 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (ec64359_4088_1_938 q p P) ec64359_4088_1_934 → @LE.le Real Real.instLE (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_909 ec64359_4088_1_934) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2064 q p P (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) ec64359_4088_1_909 ec64359_4088_1_934 (ec64359_4088_1_2711 q p P)

private theorem ec64359_4088_1_2751 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (ec64359_4088_1_938 q p P) ec64359_4088_1_931 → @LE.le Real Real.instLE (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_892 ec64359_4088_1_931) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2065 q p P (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) ec64359_4088_1_892 ec64359_4088_1_931 (ec64359_4088_1_2704 q p P)

private theorem ec64359_4088_1_2757 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_369 (ec64359_4088_1_1843 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_369 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1843 q p P) (ec64359_4088_1_2705 q p P)

private theorem ec64359_4088_1_2758 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_359 (ec64359_4088_1_1841 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_359 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1841 q p P) (ec64359_4088_1_2707 q p P)

private theorem ec64359_4088_1_2760 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_363 (ec64359_4088_1_1842 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_363 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1842 q p P) (ec64359_4088_1_2708 q p P)

private theorem ec64359_4088_1_2762 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1182 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 ec64359_4088_1_363) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2042 q p P ec64359_4088_1_363 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1842 q p P) (ec64359_4088_1_2708 q p P)

private theorem ec64359_4088_1_2764 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1182 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_625 ec64359_4088_1_371) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2040 q p P ec64359_4088_1_371 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1840 q p P) (ec64359_4088_1_2703 q p P)

private theorem ec64359_4088_1_2765 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_362 (ec64359_4088_1_1839 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_362 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1839 q p P) (ec64359_4088_1_2710 q p P)

private theorem ec64359_4088_1_2768 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_371 (ec64359_4088_1_1840 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_371 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1840 q p P) (ec64359_4088_1_2703 q p P)

private theorem ec64359_4088_1_2770 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1182 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_362) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_362 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1839 q p P) (ec64359_4088_1_2710 q p P)

private theorem ec64359_4088_1_2780 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_290 (ec64359_4088_1_1762 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_290 (ec64359_4088_1_454 q p) (ec64359_4088_1_1762 q p P) (ec64359_4088_1_2730 q p P)

private theorem ec64359_4088_1_2781 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_301 (ec64359_4088_1_1763 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_301 (ec64359_4088_1_454 q p) (ec64359_4088_1_1763 q p P) (ec64359_4088_1_2732 q p P)

private theorem ec64359_4088_1_2787 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1097 ec64359_4088_1_1008) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2305 q p P (ec64359_4088_1_2424 q p P)

private theorem ec64359_4088_1_2788 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec64359_4088_1_450 q p) (ec64359_4088_1_1669 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1098 ec64359_4088_1_1018) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2304 q p P (ec64359_4088_1_2420 q p P)

private theorem ec64359_4088_1_2792 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_4088_1_1182 q p P))) (Nat.mul (nat_lit 2) ec64359_4088_1_880) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2099 q p P (ec64359_4088_1_1182 q p P) ec64359_4088_1_880 (nat_lit 2) (ec64359_4088_1_2762 q p P)

private theorem ec64359_4088_1_2793 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_4088_1_1182 q p P))) (Nat.mul (nat_lit 2) ec64359_4088_1_887) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2068 q p P (ec64359_4088_1_1182 q p P) ec64359_4088_1_887 (nat_lit 2) (ec64359_4088_1_2764 q p P)

private theorem ec64359_4088_1_2804 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_344 (ec64359_4088_1_1817 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_344 (ec64359_4088_1_454 q p) (ec64359_4088_1_1817 q p P) (ec64359_4088_1_2758 q p P)

private theorem ec64359_4088_1_2805 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_333 (ec64359_4088_1_1816 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_333 (ec64359_4088_1_454 q p) (ec64359_4088_1_1816 q p P) (ec64359_4088_1_2765 q p P)

private theorem ec64359_4088_1_2806 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_349 (ec64359_4088_1_1813 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_349 (ec64359_4088_1_454 q p) (ec64359_4088_1_1813 q p P) (ec64359_4088_1_2768 q p P)

private theorem ec64359_4088_1_2809 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_351 (ec64359_4088_1_1814 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_351 (ec64359_4088_1_454 q p) (ec64359_4088_1_1814 q p P) (ec64359_4088_1_2760 q p P)

private theorem ec64359_4088_1_2812 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_345 (ec64359_4088_1_1815 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_345 (ec64359_4088_1_454 q p) (ec64359_4088_1_1815 q p P) (ec64359_4088_1_2757 q p P)

private theorem ec64359_4088_1_2825 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_243 (ec64359_4088_1_1749 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_243 (ec64359_4088_1_458 q p) (ec64359_4088_1_1749 q p P) (ec64359_4088_1_2780 q p P)

private theorem ec64359_4088_1_2826 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_227 (ec64359_4088_1_1748 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_227 (ec64359_4088_1_458 q p) (ec64359_4088_1_1748 q p P) (ec64359_4088_1_2781 q p P)

private theorem ec64359_4088_1_2843 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_317 (ec64359_4088_1_1791 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_317 (ec64359_4088_1_458 q p) (ec64359_4088_1_1791 q p P) (ec64359_4088_1_2809 q p P)

private theorem ec64359_4088_1_2844 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_283 (ec64359_4088_1_1792 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_283 (ec64359_4088_1_458 q p) (ec64359_4088_1_1792 q p P) (ec64359_4088_1_2804 q p P)

private theorem ec64359_4088_1_2845 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_304 (ec64359_4088_1_1795 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_304 (ec64359_4088_1_458 q p) (ec64359_4088_1_1795 q p P) (ec64359_4088_1_2812 q p P)

private theorem ec64359_4088_1_2846 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_285 (ec64359_4088_1_1794 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_285 (ec64359_4088_1_458 q p) (ec64359_4088_1_1794 q p P) (ec64359_4088_1_2806 q p P)

private theorem ec64359_4088_1_2848 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_314 (ec64359_4088_1_1793 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_314 (ec64359_4088_1_458 q p) (ec64359_4088_1_1793 q p P) (ec64359_4088_1_2805 q p P)

private theorem ec64359_4088_1_2856 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_210 (ec64359_4088_1_1737 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_210 ec64359_4088_1_403 (ec64359_4088_1_1737 q p P) (ec64359_4088_1_2825 q p P)

private theorem ec64359_4088_1_2857 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) ec64359_4088_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_210) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_210 ec64359_4088_1_403 (ec64359_4088_1_1737 q p P) (ec64359_4088_1_2825 q p P)

private theorem ec64359_4088_1_2858 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_173 (ec64359_4088_1_1738 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_173 ec64359_4088_1_403 (ec64359_4088_1_1738 q p P) (ec64359_4088_1_2826 q p P)

private theorem ec64359_4088_1_2859 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) ec64359_4088_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_173) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_173 ec64359_4088_1_403 (ec64359_4088_1_1738 q p P) (ec64359_4088_1_2826 q p P)

private theorem ec64359_4088_1_2873 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 95216) ec64359_4088_1_577 (Nat.add (Nat.add ec64359_4088_1_1935 ec64359_4088_1_1973) (Nat.mul (Nat.succ n) (Nat.add (ec64359_4088_1_589 ec64359_4088_1_413) (Nat.add ec64359_4088_1_1040 ec64359_4088_1_650))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (Nat.add ec64359_4088_1_1935 ec64359_4088_1_1973) Bool.true → @LT.lt Real Real.instLT (ec64359_4088_1_1299 q p P) (ec64359_4088_1_450 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2598 q p P (ec64359_4088_1_2230 q p P)

private theorem ec64359_4088_1_2874 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 95216) ec64359_4088_1_577 (Nat.add (Nat.add ec64359_4088_1_1935 ec64359_4088_1_1973) (Nat.mul (Nat.succ (nat_lit 127)) (Nat.add (ec64359_4088_1_589 ec64359_4088_1_413) (Nat.add ec64359_4088_1_1040 ec64359_4088_1_650))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (Nat.add ec64359_4088_1_1935 ec64359_4088_1_1973) Bool.true → @LT.lt Real Real.instLT (ec64359_4088_1_1299 q p P) (ec64359_4088_1_450 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2873 q p P (nat_lit 127)

private theorem ec64359_4088_1_2875 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 95216) ec64359_4088_1_577 (ec64359_4088_1_1866 q p P)) (Nat.add ec64359_4088_1_1935 ec64359_4088_1_1973) Bool.true → @LT.lt Real Real.instLT (ec64359_4088_1_1299 q p P) (ec64359_4088_1_450 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2874 q p P (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_2882 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec64359_4088_1_403) (Nat.mul (nat_lit 1) ec64359_4088_1_775) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2009 q p P ec64359_4088_1_403 ec64359_4088_1_775 (nat_lit 1) (ec64359_4088_1_2859 q p P)

private theorem ec64359_4088_1_2883 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec64359_4088_1_403) (Nat.mul (nat_lit 1) ec64359_4088_1_771) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2008 q p P ec64359_4088_1_403 ec64359_4088_1_771 (nat_lit 1) (ec64359_4088_1_2857 q p P)

private theorem ec64359_4088_1_2896 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2552922148) ec64359_4088_1_619 (Nat.add (Nat.add ec64359_4088_1_1957 ec64359_4088_1_2106) (Nat.mul (Nat.succ n) (Nat.add (ec64359_4088_1_637 ec64359_4088_1_362) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (Nat.add ec64359_4088_1_1957 ec64359_4088_1_2106) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_1182 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) (Nat.add ec64359_4088_1_1957 ec64359_4088_1_2106) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_1182 q p P) (nat_lit 0) (ec64359_4088_1_637 ec64359_4088_1_362) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_2051 q p P)) (ec64359_4088_1_2770 q p P)

private theorem ec64359_4088_1_2897 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2552922148) ec64359_4088_1_619 (Nat.add (Nat.add ec64359_4088_1_1957 ec64359_4088_1_2106) (Nat.mul (Nat.succ (nat_lit 2)) (Nat.add (ec64359_4088_1_637 ec64359_4088_1_362) (nat_lit 0))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (Nat.add ec64359_4088_1_1957 ec64359_4088_1_2106) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_1182 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2896 q p P (nat_lit 2)

private theorem ec64359_4088_1_2898 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (Nat.add ec64359_4088_1_1957 ec64359_4088_1_2106) Bool.true → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_1182 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2897 q p P (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_2899 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_1377 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_112) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_112 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1646 q p P) (ec64359_4088_1_2856 q p P)

private theorem ec64359_4088_1_2900 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1377 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_626 ec64359_4088_1_147) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1994 q p P ec64359_4088_1_147 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1649 q p P) (ec64359_4088_1_2858 q p P)

private theorem ec64359_4088_1_2901 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (ec64359_4088_1_1377 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_147) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_147 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1649 q p P) (ec64359_4088_1_2858 q p P)

private theorem ec64359_4088_1_2902 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_147 (ec64359_4088_1_1649 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_147 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1649 q p P) (ec64359_4088_1_2858 q p P)

private theorem ec64359_4088_1_2903 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_112 (ec64359_4088_1_1646 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_112 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1646 q p P) (ec64359_4088_1_2856 q p P)

private theorem ec64359_4088_1_2904 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1377 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 ec64359_4088_1_112) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P ec64359_4088_1_112 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1646 q p P) (ec64359_4088_1_2856 q p P)

private theorem ec64359_4088_1_2908 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) ec64359_4088_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 ec64359_4088_1_269) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P ec64359_4088_1_269 ec64359_4088_1_403 (ec64359_4088_1_1790 q p P) (ec64359_4088_1_2848 q p P)

private theorem ec64359_4088_1_2910 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_269 (ec64359_4088_1_1790 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_269 ec64359_4088_1_403 (ec64359_4088_1_1790 q p P) (ec64359_4088_1_2848 q p P)

private theorem ec64359_4088_1_2911 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_271 (ec64359_4088_1_1786 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_271 ec64359_4088_1_403 (ec64359_4088_1_1786 q p P) (ec64359_4088_1_2844 q p P)

private theorem ec64359_4088_1_2912 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) ec64359_4088_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_621 ec64359_4088_1_271) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2048 q p P ec64359_4088_1_271 ec64359_4088_1_403 (ec64359_4088_1_1786 q p P) (ec64359_4088_1_2844 q p P)

private theorem ec64359_4088_1_2913 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_230 (ec64359_4088_1_1789 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_230 ec64359_4088_1_403 (ec64359_4088_1_1789 q p P) (ec64359_4088_1_2845 q p P)

private theorem ec64359_4088_1_2914 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_266 (ec64359_4088_1_1787 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_266 ec64359_4088_1_403 (ec64359_4088_1_1787 q p P) (ec64359_4088_1_2843 q p P)

private theorem ec64359_4088_1_2916 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_244 (ec64359_4088_1_1788 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_244 ec64359_4088_1_403 (ec64359_4088_1_1788 q p P) (ec64359_4088_1_2846 q p P)

private theorem ec64359_4088_1_2918 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) ec64359_4088_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_625 ec64359_4088_1_244) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2047 q p P ec64359_4088_1_244 ec64359_4088_1_403 (ec64359_4088_1_1788 q p P) (ec64359_4088_1_2846 q p P)

private theorem ec64359_4088_1_2944 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (ec64359_4088_1_766 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_74) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_74 (ec64359_4088_1_766 q p) (ec64359_4088_1_1612 q p P) (ec64359_4088_1_2902 q p P)

private theorem ec64359_4088_1_2946 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_74 (ec64359_4088_1_1612 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_74 (ec64359_4088_1_766 q p) (ec64359_4088_1_1612 q p P) (ec64359_4088_1_2902 q p P)

private theorem ec64359_4088_1_2947 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_766 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_68) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_68 (ec64359_4088_1_766 q p) (ec64359_4088_1_1611 q p P) (ec64359_4088_1_2903 q p P)

private theorem ec64359_4088_1_2948 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_68 (ec64359_4088_1_1611 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_68 (ec64359_4088_1_766 q p) (ec64359_4088_1_1611 q p P) (ec64359_4088_1_2903 q p P)

private theorem ec64359_4088_1_2949 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec64359_4088_1_403) (Nat.mul (nat_lit 1) ec64359_4088_1_792) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2080 q p P ec64359_4088_1_403 ec64359_4088_1_792 (nat_lit 1) (ec64359_4088_1_2912 q p P)

private theorem ec64359_4088_1_2951 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec64359_4088_1_403) (Nat.mul (nat_lit 1) ec64359_4088_1_800) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2074 q p P ec64359_4088_1_403 ec64359_4088_1_800 (nat_lit 1) (ec64359_4088_1_2918 q p P)

private theorem ec64359_4088_1_2953 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec64359_4088_1_403) (Nat.mul (nat_lit 1) ec64359_4088_1_789) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2071 q p P ec64359_4088_1_403 ec64359_4088_1_789 (nat_lit 1) (ec64359_4088_1_2908 q p P)

private theorem ec64359_4088_1_2957 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_613 P) (ec64359_4088_1_418 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1080 ec64359_4088_1_954) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2367 q p P (ec64359_4088_1_2530 q p P)

private theorem ec64359_4088_1_2958 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_613 P) (ec64359_4088_1_418 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1083 ec64359_4088_1_957) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2368 q p P (ec64359_4088_1_2525 q p P)

private theorem ec64359_4088_1_2959 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_1264 q p P) ec64359_4088_1_1265 → @LE.le Real Real.instLE (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1264 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_748 ec64359_4088_1_1265) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2002 q p P (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1264 q p P) ec64359_4088_1_748 ec64359_4088_1_1265 (ec64359_4088_1_2904 q p P)

private theorem ec64359_4088_1_2960 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (ec64359_4088_1_1264 q p P) ec64359_4088_1_1263 → @LE.le Real Real.instLE (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1264 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_736 ec64359_4088_1_1263) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2017 q p P (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1264 q p P) ec64359_4088_1_736 ec64359_4088_1_1263 (ec64359_4088_1_2900 q p P)

private theorem ec64359_4088_1_2971 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (ec64359_4088_1_1377 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_621 ec64359_4088_1_175) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2048 q p P ec64359_4088_1_175 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1736 q p P) (ec64359_4088_1_2911 q p P)

private theorem ec64359_4088_1_2972 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (ec64359_4088_1_1377 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 ec64359_4088_1_176) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P ec64359_4088_1_176 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1732 q p P) (ec64359_4088_1_2910 q p P)

private theorem ec64359_4088_1_2973 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1377 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_625 ec64359_4088_1_198) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2040 q p P ec64359_4088_1_198 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1735 q p P) (ec64359_4088_1_2916 q p P)

private theorem ec64359_4088_1_2974 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_191 (ec64359_4088_1_1733 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_191 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1733 q p P) (ec64359_4088_1_2914 q p P)

private theorem ec64359_4088_1_2975 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1377 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_622 ec64359_4088_1_183) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2049 q p P ec64359_4088_1_183 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1734 q p P) (ec64359_4088_1_2913 q p P)

private theorem ec64359_4088_1_2976 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1377 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_176) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_176 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1732 q p P) (ec64359_4088_1_2910 q p P)

private theorem ec64359_4088_1_2977 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_175 (ec64359_4088_1_1736 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_175 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1736 q p P) (ec64359_4088_1_2911 q p P)

private theorem ec64359_4088_1_2978 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_183 (ec64359_4088_1_1734 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_183 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1734 q p P) (ec64359_4088_1_2913 q p P)

private theorem ec64359_4088_1_2979 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (ec64359_4088_1_1377 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 ec64359_4088_1_191) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2055 q p P ec64359_4088_1_191 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1733 q p P) (ec64359_4088_1_2914 q p P)

private theorem ec64359_4088_1_2980 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (ec64359_4088_1_1377 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_625 ec64359_4088_1_198) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2047 q p P ec64359_4088_1_198 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1735 q p P) (ec64359_4088_1_2916 q p P)

private theorem ec64359_4088_1_2981 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1377 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_621 ec64359_4088_1_175) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2041 q p P ec64359_4088_1_175 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1736 q p P) (ec64359_4088_1_2911 q p P)

private theorem ec64359_4088_1_2982 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (ec64359_4088_1_1377 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_622 ec64359_4088_1_183) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2038 q p P ec64359_4088_1_183 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1734 q p P) (ec64359_4088_1_2913 q p P)

private theorem ec64359_4088_1_2983 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_198 (ec64359_4088_1_1735 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_198 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1735 q p P) (ec64359_4088_1_2916 q p P)

private theorem ec64359_4088_1_2984 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1377 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 ec64359_4088_1_191) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2042 q p P ec64359_4088_1_191 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1733 q p P) (ec64359_4088_1_2914 q p P)

private theorem ec64359_4088_1_2985 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_176 (ec64359_4088_1_1732 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_176 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1732 q p P) (ec64359_4088_1_2910 q p P)

private theorem ec64359_4088_1_2997 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (ec64359_4088_1_1596 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 ec64359_4088_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P ec64359_4088_1_28 (ec64359_4088_1_1596 q p P) ec64359_4088_1_263 (ec64359_4088_1_2946 q p P)

private theorem ec64359_4088_1_2998 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_1596 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_14) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_14 (ec64359_4088_1_1596 q p P) ec64359_4088_1_272 (ec64359_4088_1_2948 q p P)

private theorem ec64359_4088_1_2999 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_14 ec64359_4088_1_272 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_14 (ec64359_4088_1_1596 q p P) ec64359_4088_1_272 (ec64359_4088_1_2948 q p P)

private theorem ec64359_4088_1_3000 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1596 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_626 ec64359_4088_1_28) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1994 q p P ec64359_4088_1_28 (ec64359_4088_1_1596 q p P) ec64359_4088_1_263 (ec64359_4088_1_2946 q p P)

private theorem ec64359_4088_1_3001 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1596 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 ec64359_4088_1_14) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P ec64359_4088_1_14 (ec64359_4088_1_1596 q p P) ec64359_4088_1_272 (ec64359_4088_1_2948 q p P)

private theorem ec64359_4088_1_3002 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) ec64359_4088_1_28 ec64359_4088_1_263 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1992 q p P ec64359_4088_1_28 (ec64359_4088_1_1596 q p P) ec64359_4088_1_263 (ec64359_4088_1_2946 q p P)

private theorem ec64359_4088_1_3005 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (ec64359_4088_1_1377 q p P) ec64359_4088_1_743 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_717 ec64359_4088_1_743) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2011 q p P (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P) ec64359_4088_1_717 ec64359_4088_1_743 (ec64359_4088_1_2944 q p P)

private theorem ec64359_4088_1_3006 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_1377 q p P) ec64359_4088_1_747 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_707 ec64359_4088_1_747) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2012 q p P (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P) ec64359_4088_1_707 ec64359_4088_1_747 (ec64359_4088_1_2947 q p P)

private theorem ec64359_4088_1_3013 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec64359_4088_1_1377 q p P))) (Nat.mul (nat_lit 65536) ec64359_4088_1_760) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2087 q p P (ec64359_4088_1_1377 q p P) ec64359_4088_1_760 (nat_lit 65536) (ec64359_4088_1_2975 q p P)

private theorem ec64359_4088_1_3014 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec64359_4088_1_1377 q p P))) (Nat.mul (nat_lit 65536) ec64359_4088_1_758) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2099 q p P (ec64359_4088_1_1377 q p P) ec64359_4088_1_758 (nat_lit 65536) (ec64359_4088_1_2984 q p P)

private theorem ec64359_4088_1_3015 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec64359_4088_1_1377 q p P))) (Nat.mul (nat_lit 65536) ec64359_4088_1_773) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2068 q p P (ec64359_4088_1_1377 q p P) ec64359_4088_1_773 (nat_lit 65536) (ec64359_4088_1_2973 q p P)

private theorem ec64359_4088_1_3016 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec64359_4088_1_1377 q p P))) (Nat.mul (nat_lit 65536) ec64359_4088_1_767) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2082 q p P (ec64359_4088_1_1377 q p P) ec64359_4088_1_767 (nat_lit 65536) (ec64359_4088_1_2981 q p P)

private theorem ec64359_4088_1_3017 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec64359_4088_1_1377 q p P))) (Nat.mul (nat_lit 65536) ec64359_4088_1_759) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2066 q p P (ec64359_4088_1_1377 q p P) ec64359_4088_1_759 (nat_lit 65536) (ec64359_4088_1_2976 q p P)

private theorem ec64359_4088_1_3024 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_124 (ec64359_4088_1_1711 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_124 (ec64359_4088_1_766 q p) (ec64359_4088_1_1711 q p P) (ec64359_4088_1_2978 q p P)

private theorem ec64359_4088_1_3025 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_125 (ec64359_4088_1_1709 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_125 (ec64359_4088_1_766 q p) (ec64359_4088_1_1709 q p P) (ec64359_4088_1_2983 q p P)

private theorem ec64359_4088_1_3027 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (ec64359_4088_1_766 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 ec64359_4088_1_126) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2055 q p P ec64359_4088_1_126 (ec64359_4088_1_766 q p) (ec64359_4088_1_1710 q p P) (ec64359_4088_1_2974 q p P)

private theorem ec64359_4088_1_3028 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (ec64359_4088_1_766 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_625 ec64359_4088_1_125) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2047 q p P ec64359_4088_1_125 (ec64359_4088_1_766 q p) (ec64359_4088_1_1709 q p P) (ec64359_4088_1_2983 q p P)

private theorem ec64359_4088_1_3029 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_129 (ec64359_4088_1_1708 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_129 (ec64359_4088_1_766 q p) (ec64359_4088_1_1708 q p P) (ec64359_4088_1_2977 q p P)

private theorem ec64359_4088_1_3030 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (ec64359_4088_1_766 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_622 ec64359_4088_1_124) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2038 q p P ec64359_4088_1_124 (ec64359_4088_1_766 q p) (ec64359_4088_1_1711 q p P) (ec64359_4088_1_2978 q p P)

private theorem ec64359_4088_1_3032 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_134 (ec64359_4088_1_1707 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_134 (ec64359_4088_1_766 q p) (ec64359_4088_1_1707 q p P) (ec64359_4088_1_2985 q p P)

private theorem ec64359_4088_1_3033 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_126 (ec64359_4088_1_1710 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_126 (ec64359_4088_1_766 q p) (ec64359_4088_1_1710 q p P) (ec64359_4088_1_2974 q p P)

private theorem ec64359_4088_1_3034 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (ec64359_4088_1_766 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_621 ec64359_4088_1_129) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2048 q p P ec64359_4088_1_129 (ec64359_4088_1_766 q p) (ec64359_4088_1_1708 q p P) (ec64359_4088_1_2977 q p P)

private theorem ec64359_4088_1_3037 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (ec64359_4088_1_766 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 ec64359_4088_1_134) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P ec64359_4088_1_134 (ec64359_4088_1_766 q p) (ec64359_4088_1_1707 q p P) (ec64359_4088_1_2985 q p P)

private theorem ec64359_4088_1_3039 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_109) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43184)) (ec64359_4088_1_2999 q p P)

private theorem ec64359_4088_1_3041 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P)) ec64359_4088_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_626 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1993 q p P (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 42928)) (ec64359_4088_1_3002 q p P)

private theorem ec64359_4088_1_3042 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) ec64359_4088_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 43184)) (ec64359_4088_1_2999 q p P)

private theorem ec64359_4088_1_3043 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) ec64359_4088_1_434 ec64359_4088_1_815 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1596 q p P) ec64359_4088_1_434) (Nat.add ec64359_4088_1_690 ec64359_4088_1_815) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2011 q p P (ec64359_4088_1_1596 q p P) ec64359_4088_1_434 ec64359_4088_1_690 ec64359_4088_1_815 (ec64359_4088_1_2997 q p P)

private theorem ec64359_4088_1_3044 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_1203 → @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_677 ec64359_4088_1_1203) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2013 q p P (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_677 ec64359_4088_1_1203 (ec64359_4088_1_3001 q p P)

private theorem ec64359_4088_1_3045 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_1200 → @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_684 ec64359_4088_1_1200) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2003 q p P (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_684 ec64359_4088_1_1200 (ec64359_4088_1_3000 q p P)

private theorem ec64359_4088_1_3046 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (ec64359_4088_1_1414 q p P) ec64359_4088_1_1189 → @LT.lt Real Real.instLT (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_799 ec64359_4088_1_1189) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2061 q p P (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) ec64359_4088_1_799 ec64359_4088_1_1189 (ec64359_4088_1_3017 q p P)

private theorem ec64359_4088_1_3047 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (ec64359_4088_1_1414 q p P) ec64359_4088_1_1190 → @LT.lt Real Real.instLT (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_809 ec64359_4088_1_1190) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2088 q p P (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) ec64359_4088_1_809 ec64359_4088_1_1190 (ec64359_4088_1_3014 q p P)

private theorem ec64359_4088_1_3048 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (ec64359_4088_1_1414 q p P) ec64359_4088_1_1188 → @LT.lt Real Real.instLT (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_814 ec64359_4088_1_1188) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2062 q p P (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) ec64359_4088_1_814 ec64359_4088_1_1188 (ec64359_4088_1_3015 q p P)

private theorem ec64359_4088_1_3049 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (ec64359_4088_1_1414 q p P) ec64359_4088_1_1192 → @LT.lt Real Real.instLT (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_791 ec64359_4088_1_1192) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2078 q p P (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) ec64359_4088_1_791 ec64359_4088_1_1192 (ec64359_4088_1_3016 q p P)

private theorem ec64359_4088_1_3050 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (ec64359_4088_1_1414 q p P) ec64359_4088_1_1186 → @LT.lt Real Real.instLT (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_795 ec64359_4088_1_1186) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2091 q p P (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) ec64359_4088_1_795 ec64359_4088_1_1186 (ec64359_4088_1_3013 q p P)

private theorem ec64359_4088_1_3056 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (ec64359_4088_1_1377 q p P) ec64359_4088_1_774 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_749 ec64359_4088_1_774) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2095 q p P (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P) ec64359_4088_1_749 ec64359_4088_1_774 (ec64359_4088_1_3037 q p P)

private theorem ec64359_4088_1_3057 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (ec64359_4088_1_1377 q p P) ec64359_4088_1_763 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_753 ec64359_4088_1_763) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2092 q p P (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P) ec64359_4088_1_753 ec64359_4088_1_763 (ec64359_4088_1_3028 q p P)

private theorem ec64359_4088_1_3058 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (ec64359_4088_1_1377 q p P) ec64359_4088_1_772 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_745 ec64359_4088_1_772) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2102 q p P (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P) ec64359_4088_1_745 ec64359_4088_1_772 (ec64359_4088_1_3030 q p P)

private theorem ec64359_4088_1_3059 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (ec64359_4088_1_1377 q p P) ec64359_4088_1_780 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_738 ec64359_4088_1_780) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2084 q p P (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P) ec64359_4088_1_738 ec64359_4088_1_780 (ec64359_4088_1_3027 q p P)

private theorem ec64359_4088_1_3060 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (ec64359_4088_1_1377 q p P) ec64359_4088_1_757 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_741 ec64359_4088_1_757) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2096 q p P (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P) ec64359_4088_1_741 ec64359_4088_1_757 (ec64359_4088_1_3034 q p P)

private theorem ec64359_4088_1_3061 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_73 (ec64359_4088_1_1467 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_73 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1467 q p P) (ec64359_4088_1_3024 q p P)

private theorem ec64359_4088_1_3062 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1596 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_623 ec64359_4088_1_84) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2042 q p P ec64359_4088_1_84 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1470 q p P) (ec64359_4088_1_3033 q p P)

private theorem ec64359_4088_1_3063 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1596 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_622 ec64359_4088_1_73) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2049 q p P ec64359_4088_1_73 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1467 q p P) (ec64359_4088_1_3024 q p P)

private theorem ec64359_4088_1_3064 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_84 (ec64359_4088_1_1470 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_84 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1470 q p P) (ec64359_4088_1_3033 q p P)

private theorem ec64359_4088_1_3065 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_77 (ec64359_4088_1_1469 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_77 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1469 q p P) (ec64359_4088_1_3032 q p P)

private theorem ec64359_4088_1_3066 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (ec64359_4088_1_1596 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 ec64359_4088_1_84) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2055 q p P ec64359_4088_1_84 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1470 q p P) (ec64359_4088_1_3033 q p P)

private theorem ec64359_4088_1_3067 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (ec64359_4088_1_1596 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_621 ec64359_4088_1_81) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2048 q p P ec64359_4088_1_81 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1461 q p P) (ec64359_4088_1_3029 q p P)

private theorem ec64359_4088_1_3068 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (ec64359_4088_1_1596 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_622 ec64359_4088_1_73) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2038 q p P ec64359_4088_1_73 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1467 q p P) (ec64359_4088_1_3024 q p P)

private theorem ec64359_4088_1_3069 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_83 (ec64359_4088_1_1464 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_83 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1464 q p P) (ec64359_4088_1_3025 q p P)

private theorem ec64359_4088_1_3070 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1596 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_77) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_77 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1469 q p P) (ec64359_4088_1_3032 q p P)

private theorem ec64359_4088_1_3071 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1596 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_625 ec64359_4088_1_83) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2040 q p P ec64359_4088_1_83 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1464 q p P) (ec64359_4088_1_3025 q p P)

private theorem ec64359_4088_1_3072 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_81 (ec64359_4088_1_1461 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_81 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1461 q p P) (ec64359_4088_1_3029 q p P)

private theorem ec64359_4088_1_3073 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (ec64359_4088_1_1596 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_625 ec64359_4088_1_83) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2047 q p P ec64359_4088_1_83 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1464 q p P) (ec64359_4088_1_3025 q p P)

private theorem ec64359_4088_1_3074 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1596 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_621 ec64359_4088_1_81) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2041 q p P ec64359_4088_1_81 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1461 q p P) (ec64359_4088_1_3029 q p P)

private theorem ec64359_4088_1_3075 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (ec64359_4088_1_1596 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 ec64359_4088_1_77) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P ec64359_4088_1_77 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1469 q p P) (ec64359_4088_1_3032 q p P)

private theorem ec64359_4088_1_3076 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) ec64359_4088_1_403 ec64359_4088_1_771 → @Eq Real ec64359_4088_1_403 ec64359_4088_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_646 ec64359_4088_1_771) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2010 q p P ec64359_4088_1_109 ec64359_4088_1_403 ec64359_4088_1_646 ec64359_4088_1_771 (ec64359_4088_1_3039 q p P)

private theorem ec64359_4088_1_3084 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) (ec64359_4088_1_1361 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_621 ec64359_4088_1_11) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2048 q p P ec64359_4088_1_11 (ec64359_4088_1_1361 q p P) ec64359_4088_1_270 (ec64359_4088_1_3072 q p P)

private theorem ec64359_4088_1_3085 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (ec64359_4088_1_1361 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_625 ec64359_4088_1_25) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2047 q p P ec64359_4088_1_25 (ec64359_4088_1_1361 q p P) ec64359_4088_1_232 (ec64359_4088_1_3069 q p P)

private theorem ec64359_4088_1_3086 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P) ec64359_4088_1_11 ec64359_4088_1_270 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2034 q p P ec64359_4088_1_11 (ec64359_4088_1_1361 q p P) ec64359_4088_1_270 (ec64359_4088_1_3072 q p P)

private theorem ec64359_4088_1_3087 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) (ec64359_4088_1_1361 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_622 ec64359_4088_1_29) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2038 q p P ec64359_4088_1_29 (ec64359_4088_1_1361 q p P) ec64359_4088_1_248 (ec64359_4088_1_3061 q p P)

private theorem ec64359_4088_1_3088 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) ec64359_4088_1_25 ec64359_4088_1_232 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2039 q p P ec64359_4088_1_25 (ec64359_4088_1_1361 q p P) ec64359_4088_1_232 (ec64359_4088_1_3069 q p P)

private theorem ec64359_4088_1_3089 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_41 ec64359_4088_1_256 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_41 (ec64359_4088_1_1361 q p P) ec64359_4088_1_256 (ec64359_4088_1_3065 q p P)

private theorem ec64359_4088_1_3091 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P) ec64359_4088_1_29 ec64359_4088_1_248 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2050 q p P ec64359_4088_1_29 (ec64359_4088_1_1361 q p P) ec64359_4088_1_248 (ec64359_4088_1_3061 q p P)

private theorem ec64359_4088_1_3093 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) ec64359_4088_1_10 ec64359_4088_1_267 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2045 q p P ec64359_4088_1_10 (ec64359_4088_1_1361 q p P) ec64359_4088_1_267 (ec64359_4088_1_3064 q p P)

private theorem ec64359_4088_1_3095 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (ec64359_4088_1_1361 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 ec64359_4088_1_41) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P ec64359_4088_1_41 (ec64359_4088_1_1361 q p P) ec64359_4088_1_256 (ec64359_4088_1_3065 q p P)

private theorem ec64359_4088_1_3096 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (ec64359_4088_1_1361 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 ec64359_4088_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2055 q p P ec64359_4088_1_10 (ec64359_4088_1_1361 q p P) ec64359_4088_1_267 (ec64359_4088_1_3064 q p P)

private theorem ec64359_4088_1_3097 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_655) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2016 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_655 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_1999 q p P)) (ec64359_4088_1_3042 q p P)

private theorem ec64359_4088_1_3098 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_651) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2006 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_651 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_1996 q p P)) (ec64359_4088_1_3041 q p P)

private theorem ec64359_4088_1_3099 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_655) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3097 q p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec64359_4088_1_3100 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_651) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3098 q p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec64359_4088_1_3101 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) ec64359_4088_1_434 ec64359_4088_1_848 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1596 q p P) ec64359_4088_1_434) (Nat.add ec64359_4088_1_721 ec64359_4088_1_848) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2095 q p P (ec64359_4088_1_1596 q p P) ec64359_4088_1_434 ec64359_4088_1_721 ec64359_4088_1_848 (ec64359_4088_1_3075 q p P)

private theorem ec64359_4088_1_3102 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) ec64359_4088_1_434 ec64359_4088_1_820 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1596 q p P) ec64359_4088_1_434) (Nat.add ec64359_4088_1_723 ec64359_4088_1_820) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2092 q p P (ec64359_4088_1_1596 q p P) ec64359_4088_1_434 ec64359_4088_1_723 ec64359_4088_1_820 (ec64359_4088_1_3073 q p P)

private theorem ec64359_4088_1_3103 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) ec64359_4088_1_434 ec64359_4088_1_831 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1596 q p P) ec64359_4088_1_434) (Nat.add ec64359_4088_1_710 ec64359_4088_1_831) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2096 q p P (ec64359_4088_1_1596 q p P) ec64359_4088_1_434 ec64359_4088_1_710 ec64359_4088_1_831 (ec64359_4088_1_3067 q p P)

private theorem ec64359_4088_1_3104 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_1223 → @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_722 ec64359_4088_1_1223) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2083 q p P (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_722 ec64359_4088_1_1223 (ec64359_4088_1_3071 q p P)

private theorem ec64359_4088_1_3105 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_1227 → @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_705 ec64359_4088_1_1227) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2100 q p P (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_705 ec64359_4088_1_1227 (ec64359_4088_1_3074 q p P)

private theorem ec64359_4088_1_3106 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_1226 → @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_713 ec64359_4088_1_1226) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2094 q p P (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_713 ec64359_4088_1_1226 (ec64359_4088_1_3070 q p P)

private theorem ec64359_4088_1_3107 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_1221 → @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_720 ec64359_4088_1_1221) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2075 q p P (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_720 ec64359_4088_1_1221 (ec64359_4088_1_3063 q p P)

private theorem ec64359_4088_1_3108 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_1225 → @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_708 ec64359_4088_1_1225) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2081 q p P (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) ec64359_4088_1_708 ec64359_4088_1_1225 (ec64359_4088_1_3062 q p P)

private theorem ec64359_4088_1_3109 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_664 q p) (ec64359_4088_1_613 P)) (Nat.add ec64359_4088_1_900 ec64359_4088_1_1070) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2670 q p P (ec64359_4088_1_2318 q p P)

private theorem ec64359_4088_1_3111 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_985 ec64359_4088_1_1016) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2556 q p P (ec64359_4088_1_2443 q p P)

private theorem ec64359_4088_1_3112 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_975 ec64359_4088_1_1027) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2554 q p P (ec64359_4088_1_2450 q p P)

private theorem ec64359_4088_1_3113 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_982 ec64359_4088_1_1006) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2557 q p P (ec64359_4088_1_2455 q p P)

private theorem ec64359_4088_1_3114 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_976 ec64359_4088_1_1024) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2555 q p P (ec64359_4088_1_2454 q p P)

private theorem ec64359_4088_1_3115 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_977 ec64359_4088_1_999) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2553 q p P (ec64359_4088_1_2451 q p P)

private theorem ec64359_4088_1_3121 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ (nat_lit 2421)) ec64359_4088_1_674) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2018 q p P ec64359_4088_1_674 Bool.true (nat_lit 2421) (ec64359_4088_1_3099 q p P)

private theorem ec64359_4088_1_3122 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.mul (Nat.succ (nat_lit 2357)) ec64359_4088_1_686) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2014 q p P ec64359_4088_1_686 Bool.true (nat_lit 2357) (ec64359_4088_1_3100 q p P)

private theorem ec64359_4088_1_3124 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) ec64359_4088_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_623 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2055 q p P (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1276723272)) (ec64359_4088_1_3093 q p P)

private theorem ec64359_4088_1_3125 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) ec64359_4088_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2552922148)) (ec64359_4088_1_3089 q p P)

private theorem ec64359_4088_1_3127 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723224) ec64359_4088_1_622 (ec64359_4088_1_2030 q p P)) ec64359_4088_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_622 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2038 q p P (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1276723224)) (ec64359_4088_1_3091 q p P)

private theorem ec64359_4088_1_3131 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) ec64359_4088_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_625 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2047 q p P (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1276461128)) (ec64359_4088_1_3088 q p P)

private theorem ec64359_4088_1_3132 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461080) ec64359_4088_1_621 (ec64359_4088_1_2028 q p P)) ec64359_4088_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_621 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2048 q p P (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1276461080)) (ec64359_4088_1_3086 q p P)

private theorem ec64359_4088_1_3133 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) ec64359_4088_1_166 ec64359_4088_1_692 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1361 q p P) ec64359_4088_1_166) (Nat.add ec64359_4088_1_698 ec64359_4088_1_692) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2084 q p P (ec64359_4088_1_1361 q p P) ec64359_4088_1_166 ec64359_4088_1_698 ec64359_4088_1_692 (ec64359_4088_1_3096 q p P)

private theorem ec64359_4088_1_3134 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) ec64359_4088_1_166 ec64359_4088_1_697 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1361 q p P) ec64359_4088_1_166) (Nat.add ec64359_4088_1_682 ec64359_4088_1_697) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2102 q p P (ec64359_4088_1_1361 q p P) ec64359_4088_1_166 ec64359_4088_1_682 ec64359_4088_1_697 (ec64359_4088_1_3087 q p P)

private theorem ec64359_4088_1_3135 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) ec64359_4088_1_166 ec64359_4088_1_693 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1361 q p P) ec64359_4088_1_166) (Nat.add ec64359_4088_1_683 ec64359_4088_1_693) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2092 q p P (ec64359_4088_1_1361 q p P) ec64359_4088_1_166 ec64359_4088_1_683 ec64359_4088_1_693 (ec64359_4088_1_3085 q p P)

private theorem ec64359_4088_1_3136 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) ec64359_4088_1_166 ec64359_4088_1_688 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1361 q p P) ec64359_4088_1_166) (Nat.add ec64359_4088_1_669 ec64359_4088_1_688) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2096 q p P (ec64359_4088_1_1361 q p P) ec64359_4088_1_166 ec64359_4088_1_669 ec64359_4088_1_688 (ec64359_4088_1_3084 q p P)

private theorem ec64359_4088_1_3137 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) ec64359_4088_1_166 ec64359_4088_1_685 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1361 q p P) ec64359_4088_1_166) (Nat.add ec64359_4088_1_691 ec64359_4088_1_685) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2095 q p P (ec64359_4088_1_1361 q p P) ec64359_4088_1_166 ec64359_4088_1_691 ec64359_4088_1_685 (ec64359_4088_1_3095 q p P)

private theorem ec64359_4088_1_3153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_977 ec64359_4088_1_999) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3115 q p P (ec64359_4088_1_1971 q p)

private theorem ec64359_4088_1_3154 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_985 ec64359_4088_1_1016) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3111 q p P (ec64359_4088_1_1971 q p)

private theorem ec64359_4088_1_3155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_976 ec64359_4088_1_1024) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3114 q p P (ec64359_4088_1_1971 q p)

private theorem ec64359_4088_1_3156 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_982 ec64359_4088_1_1006) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3113 q p P (ec64359_4088_1_1971 q p)

private theorem ec64359_4088_1_3157 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_975 ec64359_4088_1_1027) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3112 q p P (ec64359_4088_1_1971 q p)

private theorem ec64359_4088_1_3161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_418 q p) (ec64359_4088_1_141 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_962 ec64359_4088_1_1007) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2559 q p P (ec64359_4088_1_2503 q p P)

private theorem ec64359_4088_1_3163 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_962 ec64359_4088_1_1007) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3161 q p P (ec64359_4088_1_328 q p)

private theorem ec64359_4088_1_3164 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec64359_4088_1_109) (Nat.mul (nat_lit 1048576) ec64359_4088_1_644) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2067 q p P ec64359_4088_1_109 ec64359_4088_1_644 (nat_lit 1048576) (ec64359_4088_1_3127 q p P)

private theorem ec64359_4088_1_3165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec64359_4088_1_109) (Nat.mul (nat_lit 1048576) ec64359_4088_1_645) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2071 q p P ec64359_4088_1_109 ec64359_4088_1_645 (nat_lit 1048576) (ec64359_4088_1_3125 q p P)

private theorem ec64359_4088_1_3166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec64359_4088_1_109) (Nat.mul (nat_lit 1048576) ec64359_4088_1_648) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2080 q p P ec64359_4088_1_109 ec64359_4088_1_648 (nat_lit 1048576) (ec64359_4088_1_3132 q p P)

private theorem ec64359_4088_1_3167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec64359_4088_1_109) (Nat.mul (nat_lit 1048576) ec64359_4088_1_643) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2074 q p P ec64359_4088_1_109 ec64359_4088_1_643 (nat_lit 1048576) (ec64359_4088_1_3131 q p P)

private theorem ec64359_4088_1_3168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec64359_4088_1_109) (Nat.mul (nat_lit 1048576) ec64359_4088_1_653) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2086 q p P ec64359_4088_1_109 ec64359_4088_1_653 (nat_lit 1048576) (ec64359_4088_1_3124 q p P)

private theorem ec64359_4088_1_3181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.mul (Nat.succ (nat_lit 16383999)) ec64359_4088_1_1389) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2070 q p P ec64359_4088_1_1389 Bool.false (nat_lit 16383999) (ec64359_4088_1_3157 q p P)

private theorem ec64359_4088_1_3182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.mul (Nat.succ (nat_lit 8191999)) ec64359_4088_1_1392) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2101 q p P ec64359_4088_1_1392 Bool.false (nat_lit 8191999) (ec64359_4088_1_3153 q p P)

private theorem ec64359_4088_1_3183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.mul (Nat.succ (nat_lit 8191999)) ec64359_4088_1_1394) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2077 q p P ec64359_4088_1_1394 Bool.false (nat_lit 8191999) (ec64359_4088_1_3155 q p P)

private theorem ec64359_4088_1_3184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.mul (Nat.succ (nat_lit 8191999)) ec64359_4088_1_1391) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2085 q p P ec64359_4088_1_1391 Bool.false (nat_lit 8191999) (ec64359_4088_1_3156 q p P)

private theorem ec64359_4088_1_3185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.mul (Nat.succ (nat_lit 8191999)) ec64359_4088_1_1390) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2097 q p P ec64359_4088_1_1390 Bool.false (nat_lit 8191999) (ec64359_4088_1_3154 q p P)

private theorem ec64359_4088_1_3187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ (nat_lit 63)) ec64359_4088_1_1379) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2018 q p P ec64359_4088_1_1379 Bool.false (nat_lit 63) (ec64359_4088_1_3163 q p P)

private theorem ec64359_4088_1_3188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1184 q p P)) (Nat.mul (nat_lit 2) ec64359_4088_1_880) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1276723272) ec64359_4088_1_623 (Nat.add (Nat.add ec64359_4088_1_1955 ec64359_4088_1_2033) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec64359_4088_1_880) ec64359_4088_1_698)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (Nat.add ec64359_4088_1_1955 ec64359_4088_1_2033) s → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1184 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P) (Nat.add ec64359_4088_1_1955 ec64359_4088_1_2033) (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1184 q p P) ec64359_4088_1_698 (Nat.mul (nat_lit 2) ec64359_4088_1_880) (ec64359_4088_1_3096 q p P)

private theorem ec64359_4088_1_3189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1184 q p P)) (Nat.mul (nat_lit 2) ec64359_4088_1_887) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1276461128) ec64359_4088_1_625 (Nat.add (Nat.add ec64359_4088_1_1956 ec64359_4088_1_2105) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec64359_4088_1_887) ec64359_4088_1_683)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (Nat.add ec64359_4088_1_1956 ec64359_4088_1_2105) s → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1184 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P) (Nat.add ec64359_4088_1_1956 ec64359_4088_1_2105) (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1184 q p P) ec64359_4088_1_683 (Nat.mul (nat_lit 2) ec64359_4088_1_887) (ec64359_4088_1_3085 q p P)

private theorem ec64359_4088_1_3190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_648) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2078 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_648 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_2046 q p P)) (ec64359_4088_1_3132 q p P)

private theorem ec64359_4088_1_3191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_653) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2088 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_653 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_2053 q p P)) (ec64359_4088_1_3124 q p P)

private theorem ec64359_4088_1_3192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_644) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2091 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_644 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_2035 q p P)) (ec64359_4088_1_3127 q p P)

private theorem ec64359_4088_1_3193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_645) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2061 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_2051 q p P)) (ec64359_4088_1_3125 q p P)

private theorem ec64359_4088_1_3194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_643) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2062 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_643 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_2037 q p P)) (ec64359_4088_1_3131 q p P)

private theorem ec64359_4088_1_3195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_648) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3190 q p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec64359_4088_1_3196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_653) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3191 q p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec64359_4088_1_3197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_644) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3192 q p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec64359_4088_1_3198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_645) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3193 q p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec64359_4088_1_3199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add (nat_lit 0) ec64359_4088_1_643) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3194 q p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec64359_4088_1_3203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) ec64359_4088_1_1694 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_1412 ec64359_4088_1_1694) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2089 q p P ec64359_4088_1_1412 ec64359_4088_1_1694 Bool.false Bool.true (ec64359_4088_1_3185 q p P)

private theorem ec64359_4088_1_3204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) ec64359_4088_1_1693 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_1409 ec64359_4088_1_1693) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2073 q p P ec64359_4088_1_1409 ec64359_4088_1_1693 Bool.false Bool.true (ec64359_4088_1_3184 q p P)

private theorem ec64359_4088_1_3205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) ec64359_4088_1_1695 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_1411 ec64359_4088_1_1695) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2079 q p P ec64359_4088_1_1411 ec64359_4088_1_1695 Bool.false Bool.true (ec64359_4088_1_3182 q p P)

private theorem ec64359_4088_1_3206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) ec64359_4088_1_1691 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1407 ec64359_4088_1_1691) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2090 q p P ec64359_4088_1_1407 ec64359_4088_1_1691 Bool.false Bool.true (ec64359_4088_1_3183 q p P)

private theorem ec64359_4088_1_3207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) ec64359_4088_1_1692 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1413 ec64359_4088_1_1692) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2093 q p P ec64359_4088_1_1413 ec64359_4088_1_1692 Bool.false Bool.true (ec64359_4088_1_3181 q p P)

private theorem ec64359_4088_1_3213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) ec64359_4088_1_1525 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1395 ec64359_4088_1_1525) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2001 q p P ec64359_4088_1_1395 ec64359_4088_1_1525 Bool.false Bool.false (ec64359_4088_1_3187 q p P)

private theorem ec64359_4088_1_3214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.mul (Nat.succ (nat_lit 215371775)) ec64359_4088_1_670) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2070 q p P ec64359_4088_1_670 Bool.true (nat_lit 215371775) (ec64359_4088_1_3198 q p P)

private theorem ec64359_4088_1_3215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.mul (Nat.succ (nat_lit 107685887)) ec64359_4088_1_667) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2101 q p P ec64359_4088_1_667 Bool.true (nat_lit 107685887) (ec64359_4088_1_3199 q p P)

private theorem ec64359_4088_1_3216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.mul (Nat.succ (nat_lit 107685887)) ec64359_4088_1_671) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2085 q p P ec64359_4088_1_671 Bool.true (nat_lit 107685887) (ec64359_4088_1_3195 q p P)

private theorem ec64359_4088_1_3217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.mul (Nat.succ (nat_lit 107751423)) ec64359_4088_1_689) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2077 q p P ec64359_4088_1_689 Bool.true (nat_lit 107751423) (ec64359_4088_1_3196 q p P)

private theorem ec64359_4088_1_3218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.mul (Nat.succ (nat_lit 107751423)) ec64359_4088_1_673) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2097 q p P ec64359_4088_1_673 Bool.true (nat_lit 107751423) (ec64359_4088_1_3197 q p P)

private theorem ec64359_4088_1_3225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) ec64359_4088_1_1323 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_735 ec64359_4088_1_1323) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2089 q p P ec64359_4088_1_735 ec64359_4088_1_1323 Bool.true Bool.false (ec64359_4088_1_3218 q p P)

private theorem ec64359_4088_1_3226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) ec64359_4088_1_1326 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_731 ec64359_4088_1_1326) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2073 q p P ec64359_4088_1_731 ec64359_4088_1_1326 Bool.true Bool.false (ec64359_4088_1_3216 q p P)

private theorem ec64359_4088_1_3227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) ec64359_4088_1_1340 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_726 ec64359_4088_1_1340) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2090 q p P ec64359_4088_1_726 ec64359_4088_1_1340 Bool.true Bool.false (ec64359_4088_1_3217 q p P)

private theorem ec64359_4088_1_3228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) ec64359_4088_1_1342 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_732 ec64359_4088_1_1342) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2079 q p P ec64359_4088_1_732 ec64359_4088_1_1342 Bool.true Bool.false (ec64359_4088_1_3215 q p P)

private theorem ec64359_4088_1_3229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) ec64359_4088_1_1344 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_734 ec64359_4088_1_1344) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2093 q p P ec64359_4088_1_734 ec64359_4088_1_1344 Bool.true Bool.false (ec64359_4088_1_3214 q p P)

private theorem ec64359_4088_1_3310 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_892 ec64359_4088_1_931) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2751 q p P (ec64359_4088_1_2613 q p P)

private theorem ec64359_4088_1_3311 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_899 ec64359_4088_1_935) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2749 q p P (ec64359_4088_1_2615 q p P)

private theorem ec64359_4088_1_3312 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_893 ec64359_4088_1_929) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2748 q p P (ec64359_4088_1_2618 q p P)

private theorem ec64359_4088_1_3313 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_909 ec64359_4088_1_934) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2750 q p P (ec64359_4088_1_2617 q p P)

private theorem ec64359_4088_1_3314 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_595 P) (ec64359_4088_1_938 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_896 ec64359_4088_1_946) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2747 q p P (ec64359_4088_1_2614 q p P)

private theorem ec64359_4088_1_3323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1596 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1010 ec64359_4088_1_668) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2461 q p P (ec64359_4088_1_2998 q p P)

private theorem ec64359_4088_1_3330 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1596 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_1045 ec64359_4088_1_711) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2430 q p P (ec64359_4088_1_3068 q p P)

private theorem ec64359_4088_1_3331 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1596 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_1055 ec64359_4088_1_706) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2429 q p P (ec64359_4088_1_3066 q p P)

private theorem ec64359_4088_1_3407 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1183 q p P) ec64359_4088_1_434) (Nat.add ec64359_4088_1_881 ec64359_4088_1_815) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2721 q p P (ec64359_4088_1_2882 q p P)

private theorem ec64359_4088_1_3408 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1183 q p P) ec64359_4088_1_434) (Nat.add ec64359_4088_1_886 ec64359_4088_1_790) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2722 q p P (ec64359_4088_1_2883 q p P)

private theorem ec64359_4088_1_3422 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1395 ec64359_4088_1_1525) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3213 q p P (ec64359_4088_1_2507 q p P)

private theorem ec64359_4088_1_3429 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1180 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_884 ec64359_4088_1_1373) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2728 q p P (ec64359_4088_1_3109 q p P)

private theorem ec64359_4088_1_3433 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_717 ec64359_4088_1_743) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3005 q p P (ec64359_4088_1_2901 q p P)

private theorem ec64359_4088_1_3434 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_707 ec64359_4088_1_747) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3006 q p P (ec64359_4088_1_2899 q p P)

private theorem ec64359_4088_1_3435 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec64359_4088_1_403 ec64359_4088_1_109 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_646 ec64359_4088_1_771) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3076 q p P (ec64359_4088_1_2857 q p P)

private theorem ec64359_4088_1_3438 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_646 ec64359_4088_1_771) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3435 q p P ec64359_4088_1_523

private theorem ec64359_4088_1_3439 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1996 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1596 q p P) ec64359_4088_1_434) (Nat.add ec64359_4088_1_690 ec64359_4088_1_815) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3043 q p P (ec64359_4088_1_2882 q p P)

private theorem ec64359_4088_1_3441 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ (nat_lit 2421)) ec64359_4088_1_1198) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2018 q p P ec64359_4088_1_1198 Bool.false (nat_lit 2421) (ec64359_4088_1_3438 q p P)

private theorem ec64359_4088_1_3442 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1276723272) ec64359_4088_1_623 (Nat.add (Nat.add ec64359_4088_1_1955 ec64359_4088_1_2033) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec64359_4088_1_880) ec64359_4088_1_698)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (Nat.add ec64359_4088_1_1955 ec64359_4088_1_2033) s → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1184 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3188 q p P (ec64359_4088_1_2792 q p P)

private theorem ec64359_4088_1_3443 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1276723272) ec64359_4088_1_623 (Nat.add (Nat.add ec64359_4088_1_1955 ec64359_4088_1_2033) (Nat.mul (Nat.succ (nat_lit 2)) (Nat.add (Nat.mul (nat_lit 2) ec64359_4088_1_880) ec64359_4088_1_698)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (Nat.add ec64359_4088_1_1955 ec64359_4088_1_2033) s → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1184 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3442 q p P (nat_lit 2)

private theorem ec64359_4088_1_3444 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (Nat.add ec64359_4088_1_1955 ec64359_4088_1_2033) s → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1184 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3443 q p P (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_3445 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276723272) ec64359_4088_1_623 (ec64359_4088_1_2032 q p P)) (Nat.add ec64359_4088_1_1955 ec64359_4088_1_2033) Bool.true → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1184 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3444 q p P Bool.true

private theorem ec64359_4088_1_3447 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) ec64359_4088_1_1674 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1210 ec64359_4088_1_1674) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2001 q p P ec64359_4088_1_1210 ec64359_4088_1_1674 Bool.false Bool.false (ec64359_4088_1_3441 q p P)

private theorem ec64359_4088_1_3448 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1276461128) ec64359_4088_1_625 (Nat.add (Nat.add ec64359_4088_1_1956 ec64359_4088_1_2105) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 2) ec64359_4088_1_887) ec64359_4088_1_683)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (Nat.add ec64359_4088_1_1956 ec64359_4088_1_2105) s → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1184 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3189 q p P (ec64359_4088_1_2793 q p P)

private theorem ec64359_4088_1_3449 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1276461128) ec64359_4088_1_625 (Nat.add (Nat.add ec64359_4088_1_1956 ec64359_4088_1_2105) (Nat.mul (Nat.succ (nat_lit 2)) (Nat.add (Nat.mul (nat_lit 2) ec64359_4088_1_887) ec64359_4088_1_683)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (Nat.add ec64359_4088_1_1956 ec64359_4088_1_2105) s → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1184 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3448 q p P (nat_lit 2)

private theorem ec64359_4088_1_3450 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (Nat.add ec64359_4088_1_1956 ec64359_4088_1_2105) s → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1184 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3449 q p P (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_3451 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1276461128) ec64359_4088_1_625 (ec64359_4088_1_2031 q p P)) (Nat.add ec64359_4088_1_1956 ec64359_4088_1_2105) Bool.true → @LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1184 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3450 q p P Bool.true

private theorem ec64359_4088_1_3452 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_741 ec64359_4088_1_757) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3060 q p P (ec64359_4088_1_2971 q p P)

private theorem ec64359_4088_1_3453 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_753 ec64359_4088_1_763) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3057 q p P (ec64359_4088_1_2980 q p P)

private theorem ec64359_4088_1_3454 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_738 ec64359_4088_1_780) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3059 q p P (ec64359_4088_1_2979 q p P)

private theorem ec64359_4088_1_3455 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_749 ec64359_4088_1_774) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3056 q p P (ec64359_4088_1_2972 q p P)

private theorem ec64359_4088_1_3456 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_766 q p) (ec64359_4088_1_1377 q p P)) (Nat.add ec64359_4088_1_745 ec64359_4088_1_772) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3058 q p P (ec64359_4088_1_2982 q p P)

private theorem ec64359_4088_1_3458 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1596 q p P) ec64359_4088_1_434) (Nat.add ec64359_4088_1_721 ec64359_4088_1_848) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3101 q p P (ec64359_4088_1_2953 q p P)

private theorem ec64359_4088_1_3459 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1596 q p P) ec64359_4088_1_434) (Nat.add ec64359_4088_1_723 ec64359_4088_1_820) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3102 q p P (ec64359_4088_1_2951 q p P)

private theorem ec64359_4088_1_3460 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1596 q p P) ec64359_4088_1_434) (Nat.add ec64359_4088_1_710 ec64359_4088_1_831) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3103 q p P (ec64359_4088_1_2949 q p P)

private theorem ec64359_4088_1_3481 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1361 q p P) ec64359_4088_1_166) (Nat.add ec64359_4088_1_691 ec64359_4088_1_685) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3137 q p P (ec64359_4088_1_3165 q p P)

private theorem ec64359_4088_1_3482 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2035 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1361 q p P) ec64359_4088_1_166) (Nat.add ec64359_4088_1_682 ec64359_4088_1_697) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3134 q p P (ec64359_4088_1_3164 q p P)

private theorem ec64359_4088_1_3483 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2053 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1361 q p P) ec64359_4088_1_166) (Nat.add ec64359_4088_1_698 ec64359_4088_1_692) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3133 q p P (ec64359_4088_1_3168 q p P)

private theorem ec64359_4088_1_3484 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2037 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1361 q p P) ec64359_4088_1_166) (Nat.add ec64359_4088_1_683 ec64359_4088_1_693) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3135 q p P (ec64359_4088_1_3167 q p P)

private theorem ec64359_4088_1_3485 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2046 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1361 q p P) ec64359_4088_1_166) (Nat.add ec64359_4088_1_669 ec64359_4088_1_688) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3136 q p P (ec64359_4088_1_3166 q p P)

private theorem ec64359_4088_1_3487 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1613 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_1021 ec64359_4088_1_1211) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2462 q p P (ec64359_4088_1_3439 q p P)

private theorem ec64359_4088_1_3488 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1613 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_1050 ec64359_4088_1_1229) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2432 q p P (ec64359_4088_1_3460 q p P)

private theorem ec64359_4088_1_3489 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1613 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1064 ec64359_4088_1_1230) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2433 q p P (ec64359_4088_1_3458 q p P)

private theorem ec64359_4088_1_3490 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1613 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_1047 ec64359_4088_1_1231) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2431 q p P (ec64359_4088_1_3459 q p P)

private theorem ec64359_4088_1_3503 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1264 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_748 ec64359_4088_1_1265) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2959 q p P (ec64359_4088_1_3408 q p P)

private theorem ec64359_4088_1_3504 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1264 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_736 ec64359_4088_1_1263) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2960 q p P (ec64359_4088_1_3407 q p P)

private theorem ec64359_4088_1_3558 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add ec64359_4088_1_684 ec64359_4088_1_1200) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3045 q p P (ec64359_4088_1_3433 q p P)

private theorem ec64359_4088_1_3559 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_677 ec64359_4088_1_1203) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3044 q p P (ec64359_4088_1_3434 q p P)

private theorem ec64359_4088_1_3574 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_708 ec64359_4088_1_1225) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3108 q p P (ec64359_4088_1_3454 q p P)

private theorem ec64359_4088_1_3575 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_705 ec64359_4088_1_1227) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3105 q p P (ec64359_4088_1_3452 q p P)

private theorem ec64359_4088_1_3576 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_722 ec64359_4088_1_1223) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3104 q p P (ec64359_4088_1_3453 q p P)

private theorem ec64359_4088_1_3577 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_720 ec64359_4088_1_1221) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3107 q p P (ec64359_4088_1_3456 q p P)

private theorem ec64359_4088_1_3578 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1593 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_713 ec64359_4088_1_1226) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3106 q p P (ec64359_4088_1_3455 q p P)

private theorem ec64359_4088_1_3582 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add ec64359_4088_1_814 ec64359_4088_1_1188) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3048 q p P (ec64359_4088_1_3484 q p P)

private theorem ec64359_4088_1_3583 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add ec64359_4088_1_791 ec64359_4088_1_1192) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3049 q p P (ec64359_4088_1_3485 q p P)

private theorem ec64359_4088_1_3584 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add ec64359_4088_1_809 ec64359_4088_1_1190) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3047 q p P (ec64359_4088_1_3483 q p P)

private theorem ec64359_4088_1_3585 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add ec64359_4088_1_795 ec64359_4088_1_1186) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3050 q p P (ec64359_4088_1_3482 q p P)

private theorem ec64359_4088_1_3586 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (ec64359_4088_1_1383 q p P) (ec64359_4088_1_1414 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_799 ec64359_4088_1_1189) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3046 q p P (ec64359_4088_1_3481 q p P)

private theorem ec64359_4088_1_3593 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1210 ec64359_4088_1_1674) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3447 q p P (ec64359_4088_1_3422 q p P)

private theorem ec64359_4088_1_3668 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_394 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec64359_4088_1_1978 q p

private theorem ec64359_4088_1_3670 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1808 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1808 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1808 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1811 q p P

private theorem ec64359_4088_1_3672 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1834 q p P

private theorem ec64359_4088_1_3673 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2073 q p P

private theorem ec64359_4088_1_3674 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2090 q p P

private theorem ec64359_4088_1_3675 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1888 q p P

private theorem ec64359_4088_1_3677 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2085 q p P

private theorem ec64359_4088_1_3679 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1808 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1810 q p P

private theorem ec64359_4088_1_3680 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2079 q p P

private theorem ec64359_4088_1_3681 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P)) (ec64359_4088_1_1667 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_139 ec64359_4088_1_65) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2108 q p P

private theorem ec64359_4088_1_3682 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_209 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1821 q p P

private theorem ec64359_4088_1_3683 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1828 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1828 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1832 q p P

private theorem ec64359_4088_1_3684 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2097 q p P

private theorem ec64359_4088_1_3685 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2001 q p P

private theorem ec64359_4088_1_3686 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2093 q p P

private theorem ec64359_4088_1_3687 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1826 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1826 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1831 q p P

private theorem ec64359_4088_1_3688 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2101 q p P

private theorem ec64359_4088_1_3689 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P)) (ec64359_4088_1_1667 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_194 ec64359_4088_1_128) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2118 q p P

private theorem ec64359_4088_1_3690 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_730 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1361 q p P))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1595 q p P

private theorem ec64359_4088_1_3691 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) ec64359_4088_1_128 (ec64359_4088_1_1697 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2117 q p P

private theorem ec64359_4088_1_3692 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_938 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_593 P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1586 q p P

private theorem ec64359_4088_1_3693 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2089 q p P

private theorem ec64359_4088_1_3694 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1594 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_139 ec64359_4088_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2122 q p P

private theorem ec64359_4088_1_3695 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2018 q p P

private theorem ec64359_4088_1_3698 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1828 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1828 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1828 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1830 q p P

private theorem ec64359_4088_1_3700 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2070 q p P

private theorem ec64359_4088_1_3701 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_1594 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_1361 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2128 q p P

private theorem ec64359_4088_1_3702 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2014 q p P

private theorem ec64359_4088_1_3703 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_1361 q p P) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1361 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1361 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1378 q p P

private theorem ec64359_4088_1_3704 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), (@LE.le Real Real.instLE (ec64359_4088_1_1361 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_1361 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1374 q p P

private theorem ec64359_4088_1_3707 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_209 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1823 q p P

private theorem ec64359_4088_1_3709 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) ec64359_4088_1_145 (ec64359_4088_1_1696 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2116 q p P

private theorem ec64359_4088_1_3710 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_548 q p) → @LE.le Real Real.instLE (ec64359_4088_1_853 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_548 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_853 q p P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_548 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec64359_4088_1_853 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_548 q p) → @LE.le Real Real.instLE (ec64359_4088_1_548 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_853 q p P) → @LE.le Real Real.instLE (ec64359_4088_1_853 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_548 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_853 q p P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_548 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_853 q p P))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1193 q p P

private theorem ec64359_4088_1_3712 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2015 q p P

private theorem ec64359_4088_1_3713 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec64359_4088_1_1361 q p P)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec64359_4088_1_1361 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec64359_4088_1_1182 q p P))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec64359_4088_1_1361 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec64359_4088_1_1182 q p P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1635 q p P

private theorem ec64359_4088_1_3715 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_194 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1829 q p P

private theorem ec64359_4088_1_3716 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2077 q p P

private theorem ec64359_4088_1_3717 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_593 P) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_593 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_397 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (hx : @LE.le Real Real.instLE (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))) ↦ ec64359_4088_1_901 q p P hx

private theorem ec64359_4088_1_3718 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p)) → @LT.lt Real Real.instLT (ec64359_4088_1_3669 q p) (ec64359_4088_1_3678 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec64359_4088_1_3678 q p P) (ec64359_4088_1_3669 q p) h

private theorem ec64359_4088_1_3719 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_3669 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_3678 q p P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec64359_4088_1_3669 q p) (ec64359_4088_1_3678 q p P) (ec64359_4088_1_3718 q p P h) (ec64359_4088_1_3668 q p)

private theorem ec64359_4088_1_3720 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3678 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3669 q p) (ec64359_4088_1_3678 q p P) ((ec64359_4088_1_424 q p).2.2.1 (ec64359_4088_1_52 q p ec64359_4088_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 20))).1) (ec64359_4088_1_3718 q p P h)

private theorem ec64359_4088_1_3722 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1808 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1808 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1808 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3670 q p P

private theorem ec64359_4088_1_3723 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1808 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3679 q p P

private theorem ec64359_4088_1_3724 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P)) (ec64359_4088_1_1667 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_139 ec64359_4088_1_65) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3681 q p P

private theorem ec64359_4088_1_3726 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3685 q p P

private theorem ec64359_4088_1_3727 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_1799 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1594 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_139 ec64359_4088_1_20) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3694 q p P

private theorem ec64359_4088_1_3728 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3684 q p P

private theorem ec64359_4088_1_3730 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3674 q p P

private theorem ec64359_4088_1_3734 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2053 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3716 q p P

private theorem ec64359_4088_1_3735 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2035 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3693 q p P

private theorem ec64359_4088_1_3736 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3695 q p P

private theorem ec64359_4088_1_3737 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_3669 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_3678 q p P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p))) ↦ ec64359_4088_1_3719 q p P h

private theorem ec64359_4088_1_3738 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3678 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p))) ↦ ec64359_4088_1_3720 q p P h

private theorem ec64359_4088_1_3739 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3705 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_3725 q p P) (Nat.add ec64359_4088_1_200 (nat_lit 0)) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3705 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_3725 q p P) (ec64359_4088_1_3729 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_200 (nat_lit 0) (ec64359_4088_1_1807 q p P (nat_lit 1) (ec64359_4088_1_3729 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec64359_4088_1_2121 q p P)) (ec64359_4088_1_3723 q p P) h

private theorem ec64359_4088_1_3740 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3705 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec64359_4088_1_3731 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec64359_4088_1_3721 q p P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3705 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ ec64359_4088_1_67 (nat_lit 0) (ec64359_4088_1_3731 q p P) (ec64359_4088_1_3721 q p P) (ec64359_4088_1_3738 q p P h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_3732 q p P) (Nat.add ec64359_4088_1_537 ec64359_4088_1_254) (ec64359_4088_1_3731 q p P) (ec64359_4088_1_3721 q p P) ec64359_4088_1_302 ec64359_4088_1_226 (ec64359_4088_1_3724 q p P) (ec64359_4088_1_3727 q p P) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec64359_4088_1_2172 q p P (ec64359_4088_1_3739 q p P h_1)))

private theorem ec64359_4088_1_3741 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3705 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3721 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3705 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec64359_4088_1_139 (ec64359_4088_1_3732 q p P) (Nat.add ec64359_4088_1_254 ec64359_4088_1_704) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3721 q p P) (nat_lit 0) ec64359_4088_1_226 (ec64359_4088_1_3723 q p P) (ec64359_4088_1_3727 q p P) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec64359_4088_1_3722 q p P ec64359_4088_1_254 ec64359_4088_1_704 Bool.false Bool.true (ec64359_4088_1_3739 q p P h_1) (ec64359_4088_1_3722 q p P ec64359_4088_1_329 ec64359_4088_1_537 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec64359_4088_1_3725 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3731 q p P) (nat_lit 0) ec64359_4088_1_302 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_3725 q p P)) (ec64359_4088_1_3724 q p P) (ec64359_4088_1_3738 q p P h)) (ec64359_4088_1_2160 q p P)))

private theorem ec64359_4088_1_3742 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3705 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_730 q p) (ec64359_4088_1_1361 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_730 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_1361 q p P))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3705 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ ec64359_4088_1_3690 q p P (ec64359_4088_1_3741 q p P h h_1)

private theorem ec64359_4088_1_3745 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P)) (ec64359_4088_1_1667 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_194 ec64359_4088_1_128) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3689 q p P

private theorem ec64359_4088_1_3746 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3702 q p P

private theorem ec64359_4088_1_3747 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3677 q p P

private theorem ec64359_4088_1_3748 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3672 q p P

private theorem ec64359_4088_1_3749 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1881 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3675 q p P

private theorem ec64359_4088_1_3750 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3686 q p P

private theorem ec64359_4088_1_3751 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_194 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3715 q p P

private theorem ec64359_4088_1_3752 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3700 q p P

private theorem ec64359_4088_1_3753 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1828 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1828 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1828 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3698 q p P

private theorem ec64359_4088_1_3755 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3680 q p P

private theorem ec64359_4088_1_3757 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2037 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3688 q p P

private theorem ec64359_4088_1_3758 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) ec64359_4088_1_145 (ec64359_4088_1_1696 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3709 q p P

private theorem ec64359_4088_1_3760 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) ec64359_4088_1_128 (ec64359_4088_1_1697 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3691 q p P

private theorem ec64359_4088_1_3761 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1828 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1828 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3683 q p P

private theorem ec64359_4088_1_3762 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_548 q p) → @LE.le Real Real.instLE (ec64359_4088_1_853 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_548 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_853 q p P) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec64359_4088_1_548 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec64359_4088_1_853 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_548 q p) → @LE.le Real Real.instLE (ec64359_4088_1_548 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_853 q p P) → @LE.le Real Real.instLE (ec64359_4088_1_853 q p P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_548 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_853 q p P)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec64359_4088_1_548 q p) (ec64359_4088_1_853 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_548 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_853 q p P))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3710 q p P

private theorem ec64359_4088_1_3766 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_209 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3682 q p P

private theorem ec64359_4088_1_3768 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1996 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3712 q p P

private theorem ec64359_4088_1_3769 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1826 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1826 q p P) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1826 q p P) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3687 q p P

private theorem ec64359_4088_1_3771 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_209 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3707 q p P

private theorem ec64359_4088_1_3772 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2046 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3673 q p P

private theorem ec64359_4088_1_3773 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_3669 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_3678 q p P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p))) ↦ ec64359_4088_1_3719 q p P h

private theorem ec64359_4088_1_3774 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p)) → @LT.lt Real Real.instLT (ec64359_4088_1_3669 q p) (ec64359_4088_1_3678 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p))) ↦ ec64359_4088_1_3718 q p P h

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem goal_bound_q846_oai (h : P ∈ l.contact) : goal p P ≤ l.aff p.k P + p.zeta := by
  rw [slope_decomp p.k_pos, h.2]
  have hZ := contact_zone h
  have hx := zone_upper_q846 p.k_pos le_rfl hZ
  have hy : P 1 ≤ p.T * P 0 :=
    (div_le_iff₀ (zone_pos_q846 p.k_pos hZ)).mp h.1.2.2
  have hz : p.psi (P 0 / p.k) ≤ q := p.psi_cover.1 _ (zone_band_q846 hZ)
  have hsum :
      p.sigma * p.k * p.psi (P 0 / p.k) +
        p.kappa * (2 * p.T * P 0 + P 1) ≤ p.zeta := by
    exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p)) fun (h : Not (@LE.le Real Real.instLE (ec64359_4088_1_1667 q p P) (ec64359_4088_1_437 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec64359_4088_1_3705 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3705 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) (Nat.add ec64359_4088_1_1944 ec64359_4088_1_2109) (ec64359_4088_1_3726 q p P ec64359_4088_1_1944 ec64359_4088_1_2109 Bool.true Bool.true (ec64359_4088_1_3726 q p P ec64359_4088_1_1802 ec64359_4088_1_1857 Bool.true Bool.false (ec64359_4088_1_3726 q p P ec64359_4088_1_1598 ec64359_4088_1_1729 Bool.true Bool.false (ec64359_4088_1_3726 q p P ec64359_4088_1_1419 ec64359_4088_1_728 Bool.false Bool.true (ec64359_4088_1_3736 q p P ec64359_4088_1_1400 Bool.false (nat_lit 63) (ec64359_4088_1_2957 q p P (ec64359_4088_1_3717 q p P hx (ec64359_4088_1_615 P (ec64359_4088_1_3692 q p P (ec64359_4088_1_2743 q p P (ec64359_4088_1_3735 q p P ec64359_4088_1_1953 ec64359_4088_1_2027 Bool.true Bool.true (ec64359_4088_1_3735 q p P ec64359_4088_1_1796 ec64359_4088_1_1873 Bool.true Bool.false (ec64359_4088_1_3735 q p P ec64359_4088_1_1572 ec64359_4088_1_1743 Bool.true Bool.false (ec64359_4088_1_3225 q p P
    (ec64359_4088_1_3310 q p P hy)) (ec64359_4088_1_3592_q846 q p P)) (ec64359_4088_1_3653_q846 q p P)) (ec64359_4088_1_3630_q846 q p P (ec64359_4088_1_3735 q p P ec64359_4088_1_1761 ec64359_4088_1_1745 Bool.true Bool.true (ec64359_4088_1_3203 q p P (ec64359_4088_1_3735 q p P ec64359_4088_1_1492 ec64359_4088_1_1551 Bool.true Bool.false (ec64359_4088_1_3728 q p P ec64359_4088_1_1475 Bool.true (nat_lit 65535) (ec64359_4088_1_2739 q p P (ec64359_4088_1_3737 q p P h))) (ec64359_4088_1_3556_q846 q p P))) (ec64359_4088_1_3735 q p P ec64359_4088_1_1496 ec64359_4088_1_1651 Bool.false Bool.true (ec64359_4088_1_3728 q p P ec64359_4088_1_1479 Bool.false (nat_lit 65535) (ec64359_4088_1_3577 q p P (ec64359_4088_1_3742 q p P h h_1))) (ec64359_4088_1_3735 q p P ec64359_4088_1_1444 ec64359_4088_1_1318 Bool.true Bool.false (ec64359_4088_1_3585 q p P (ec64359_4088_1_3743_q846 q p P h h_1)) (ec64359_4088_1_3728 q p P ec64359_4088_1_1302 Bool.false (nat_lit 65535) (ec64359_4088_1_3330 q p P (ec64359_4088_1_3740 q p P h h_1)))))))))))))) (ec64359_4088_1_3121 q p P)) (ec64359_4088_1_3593 q p P)) (ec64359_4088_1_3652_q846 q p P)) (ec64359_4088_1_3637_q846 q p P (ec64359_4088_1_3726 q p P ec64359_4088_1_1772 ec64359_4088_1_1747 Bool.true Bool.false (ec64359_4088_1_3726 q p P ec64359_4088_1_1463 ec64359_4088_1_1714 Bool.true Bool.false (ec64359_4088_1_3736 q p P ec64359_4088_1_1439 Bool.true (nat_lit 63) (ec64359_4088_1_2788 q p P (ec64359_4088_1_3737 q p P h))) (ec64359_4088_1_3624_q846 q p P)) (ec64359_4088_1_3726 q p P ec64359_4088_1_1451 ec64359_4088_1_1658 Bool.false Bool.false
    (ec64359_4088_1_3736 q p P ec64359_4088_1_1429 Bool.false (nat_lit 63) (ec64359_4088_1_3559 q p P (ec64359_4088_1_3742 q p P h h_1))) (ec64359_4088_1_3726 q p P ec64359_4088_1_1292 ec64359_4088_1_1548 Bool.false Bool.false (ec64359_4088_1_3736 q p P ec64359_4088_1_1281 Bool.false (nat_lit 63) (ec64359_4088_1_3323 q p P (ec64359_4088_1_3740 q p P h h_1))) (ec64359_4088_1_3736 q p P ec64359_4088_1_1535 Bool.false (nat_lit 63) (ec64359_4088_1_3503 q p P (ec64359_4088_1_3713 q p P (ec64359_4088_1_3704 q p P (ec64359_4088_1_3701 q p P (ec64359_4088_1_3741 q p P h h_1))) (ec64359_4088_1_3445 q p P (ec64359_4088_1_3730 q p P ec64359_4088_1_1955 ec64359_4088_1_2033 Bool.true Bool.true (ec64359_4088_1_3730 q p P ec64359_4088_1_1798 ec64359_4088_1_1875 Bool.true Bool.false (ec64359_4088_1_3730 q p P ec64359_4088_1_1580 ec64359_4088_1_1740 Bool.true Bool.false (ec64359_4088_1_3227 q p P (ec64359_4088_1_3734 q p P ec64359_4088_1_1331 Bool.false (nat_lit 3) (ec64359_4088_1_3314 q p P hy))) (ec64359_4088_1_3588_q846 q p P)) (ec64359_4088_1_3656_q846 q p P)) (ec64359_4088_1_3633_q846 q p P (ec64359_4088_1_3730 q p P ec64359_4088_1_1757 ec64359_4088_1_1746 Bool.true Bool.true (ec64359_4088_1_3206 q p P (ec64359_4088_1_3730 q p P ec64359_4088_1_1490 ec64359_4088_1_1550 Bool.true Bool.false (ec64359_4088_1_3734 q p P ec64359_4088_1_1483 Bool.true (nat_lit 65535) (ec64359_4088_1_2738 q p P (ec64359_4088_1_3737 q p P h))) (ec64359_4088_1_3557_q846 q p P))) (ec64359_4088_1_3730 q p P ec64359_4088_1_1488 ec64359_4088_1_1652 Bool.false Bool.true
    (ec64359_4088_1_3734 q p P ec64359_4088_1_1478 Bool.false (nat_lit 65535) (ec64359_4088_1_3574 q p P (ec64359_4088_1_3742 q p P h h_1))) (ec64359_4088_1_3730 q p P ec64359_4088_1_1440 ec64359_4088_1_1319 Bool.true Bool.false (ec64359_4088_1_3584 q p P (ec64359_4088_1_3743_q846 q p P h h_1)) (ec64359_4088_1_3734 q p P ec64359_4088_1_1303 Bool.false (nat_lit 65535) (ec64359_4088_1_3331 q p P (ec64359_4088_1_3740 q p P h h_1))))))))))))))))) (@Eq.refl Bool Bool.true)) fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3705 q p P)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 42928) ec64359_4088_1_626 (ec64359_4088_1_1985 q p P) (Nat.add ec64359_4088_1_1945 ec64359_4088_1_2115) (ec64359_4088_1_3768 q p P ec64359_4088_1_1945 ec64359_4088_1_2115 Bool.true Bool.true (ec64359_4088_1_3768 q p P ec64359_4088_1_1803 ec64359_4088_1_1858 Bool.true Bool.false (ec64359_4088_1_3768 q p P ec64359_4088_1_1597 ec64359_4088_1_1731 Bool.true Bool.false (ec64359_4088_1_3768 q p P ec64359_4088_1_1420 ec64359_4088_1_727 Bool.false Bool.true (ec64359_4088_1_3746 q p P ec64359_4088_1_1401 Bool.false (nat_lit 63) (ec64359_4088_1_2958 q p P (ec64359_4088_1_3717 q p P hx (ec64359_4088_1_615 P (ec64359_4088_1_3692 q p P (ec64359_4088_1_2746 q p P (ec64359_4088_1_3772 q p P ec64359_4088_1_1954 ec64359_4088_1_2104 Bool.true Bool.true (ec64359_4088_1_3772 q p P ec64359_4088_1_1797 ec64359_4088_1_1874 Bool.true Bool.false
    (ec64359_4088_1_3772 q p P ec64359_4088_1_1573 ec64359_4088_1_1742 Bool.true Bool.false (ec64359_4088_1_3226 q p P (ec64359_4088_1_3312 q p P hy)) (ec64359_4088_1_3591_q846 q p P)) (ec64359_4088_1_3654_q846 q p P)) (ec64359_4088_1_3631_q846 q p P (ec64359_4088_1_3772 q p P ec64359_4088_1_1759 ec64359_4088_1_1767 Bool.true Bool.true (ec64359_4088_1_3204 q p P (ec64359_4088_1_3772 q p P ec64359_4088_1_1495 ec64359_4088_1_1552 Bool.true Bool.false (ec64359_4088_1_3747 q p P ec64359_4088_1_1474 Bool.true (nat_lit 65535) (ec64359_4088_1_2737 q p P (ec64359_4088_1_3773 q p P h))) (ec64359_4088_1_3553_q846 q p P))) (ec64359_4088_1_3772 q p P ec64359_4088_1_1493 ec64359_4088_1_1699 Bool.false Bool.true (ec64359_4088_1_3747 q p P ec64359_4088_1_1476 Bool.false (nat_lit 65535) (ec64359_4088_1_3575 q p P (ec64359_4088_1_3690 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (Nat.add ec64359_4088_1_1052 ec64359_4088_1_606) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3754 q p P) (nat_lit 0) (ec64359_4088_1_218 ec64359_4088_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_3766 q p P ec64359_4088_1_43 (ec64359_4088_1_3754 q p P) (ec64359_4088_1_1212 q p P) (ec64359_4088_1_2124 q p P)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec64359_4088_1_3748 q p P ec64359_4088_1_1052 ec64359_4088_1_606 Bool.true Bool.true (ec64359_4088_1_3748 q p P ec64359_4088_1_530 ec64359_4088_1_608 Bool.true Bool.false
    (ec64359_4088_1_3769 q p P (ec64359_4088_1_3744 q p) (ec64359_4088_1_3756 q p P) ec64359_4088_1_341 ec64359_4088_1_374 (ec64359_4088_1_3766 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (ec64359_4088_1_3771 q p P ec64359_4088_1_145 (ec64359_4088_1_3756 q p P) (ec64359_4088_1_1696 q p P) (ec64359_4088_1_1827 q p P)) (ec64359_4088_1_3774 q p P h)) (ec64359_4088_1_2213 q p P)) (ec64359_4088_1_3748 q p P ec64359_4088_1_289 ec64359_4088_1_483 Bool.true Bool.true (ec64359_4088_1_3769 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3767 q p P) (nat_lit 0) ec64359_4088_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_2132 q p P) h_1) (ec64359_4088_1_3769 q p P (ec64359_4088_1_3770 q p P) (ec64359_4088_1_3744 q p) ec64359_4088_1_294 ec64359_4088_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_3763 q p P) (ec64359_4088_1_3767 q p P) ec64359_4088_1_237 (nat_lit 2) (ec64359_4088_1_3766 q p P (nat_lit 1) (ec64359_4088_1_3767 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec64359_4088_1_2130 q p P))) (ec64359_4088_1_3771 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le
    (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P)) (ec64359_4088_1_450 q p) (ec64359_4088_1_1299 q p P) (ec64359_4088_1_97 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3767 q p P) (ec64359_4088_1_3668 q p)) (ec64359_4088_1_2875 q p P (ec64359_4088_1_3650_q846 q p P (ec64359_4088_1_3573_q846 q p P (ec64359_4088_1_3393_q846 q p P (ec64359_4088_1_3038_q846 q p P (ec64359_4088_1_1893 q p P ec64359_4088_1_1626 ec64359_4088_1_1355 Bool.false Bool.false (ec64359_4088_1_3749 q p P ec64359_4088_1_1616 Bool.false (nat_lit 127) (ec64359_4088_1_2232 q p P ((ec64359_4088_1_3762 q p P).2.2.2.2.2.1 h_1))) (ec64359_4088_1_3749 q p P ec64359_4088_1_1345 Bool.false (nat_lit 127) (ec64359_4088_1_2346 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_3759 q p P) (ec64359_4088_1_54 q) hz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_4088_1_3767 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_4088_1_3762 q p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_548 q p) (ec64359_4088_1_2120 q p))) h_1)))))))))))))))))))) (ec64359_4088_1_3772 q p P ec64359_4088_1_1441 ec64359_4088_1_1584 Bool.true Bool.false
    (ec64359_4088_1_3583 q p P (ec64359_4088_1_3703 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3714 q p P) (ec64359_4088_1_3704 q p P (ec64359_4088_1_3701 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (Nat.add ec64359_4088_1_1052 ec64359_4088_1_606) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3754 q p P) (nat_lit 0) (ec64359_4088_1_218 ec64359_4088_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_3766 q p P ec64359_4088_1_43 (ec64359_4088_1_3754 q p P) (ec64359_4088_1_1212 q p P) (ec64359_4088_1_2124 q p P)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec64359_4088_1_3748 q p P ec64359_4088_1_1052 ec64359_4088_1_606 Bool.true Bool.true (ec64359_4088_1_3748 q p P ec64359_4088_1_530 ec64359_4088_1_608 Bool.true Bool.false (ec64359_4088_1_3769 q p P (ec64359_4088_1_3744 q p) (ec64359_4088_1_3756 q p P) ec64359_4088_1_341 ec64359_4088_1_374 (ec64359_4088_1_3766 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (ec64359_4088_1_3771 q p P ec64359_4088_1_145 (ec64359_4088_1_3756 q p P) (ec64359_4088_1_1696 q p P) (ec64359_4088_1_1827 q p P)) (ec64359_4088_1_3774 q p P h)) (ec64359_4088_1_2213 q p P)) (ec64359_4088_1_3748 q p P ec64359_4088_1_289 ec64359_4088_1_483 Bool.true Bool.true (ec64359_4088_1_3769 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec64359_4088_1_3767 q p P) (nat_lit 0) ec64359_4088_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_2132 q p P) h_1) (ec64359_4088_1_3769 q p P (ec64359_4088_1_3770 q p P) (ec64359_4088_1_3744 q p) ec64359_4088_1_294 ec64359_4088_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_3763 q p P) (ec64359_4088_1_3767 q p P) ec64359_4088_1_237 (nat_lit 2) (ec64359_4088_1_3766 q p P (nat_lit 1) (ec64359_4088_1_3767 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec64359_4088_1_2130 q p P))) (ec64359_4088_1_3771 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P)) (ec64359_4088_1_450 q p) (ec64359_4088_1_1299 q p P) (ec64359_4088_1_97 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3767 q p P) (ec64359_4088_1_3668 q p)) (ec64359_4088_1_2875 q p P (ec64359_4088_1_3650_q846 q p P (ec64359_4088_1_3573_q846 q p P (ec64359_4088_1_3393_q846 q p P (ec64359_4088_1_3038_q846 q p P (ec64359_4088_1_1893 q p P ec64359_4088_1_1626 ec64359_4088_1_1355 Bool.false Bool.false (ec64359_4088_1_3749 q p P ec64359_4088_1_1616 Bool.false (nat_lit 127) (ec64359_4088_1_2232 q p P ((ec64359_4088_1_3762 q p P).2.2.2.2.2.1 h_1)))
    (ec64359_4088_1_3749 q p P ec64359_4088_1_1345 Bool.false (nat_lit 127) (ec64359_4088_1_2346 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_3759 q p P) (ec64359_4088_1_54 q) hz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_4088_1_3767 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_4088_1_3762 q p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_548 q p) (ec64359_4088_1_2120 q p))) h_1)))))))))))))))))))))) (ec64359_4088_1_3747 q p P ec64359_4088_1_1577 Bool.false (nat_lit 65535) (ec64359_4088_1_3488 q p P (ec64359_4088_1_97 (ec64359_4088_1_3756 q p P) (ec64359_4088_1_3754 q p P) (ec64359_4088_1_3720 q p P h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) (Nat.add ec64359_4088_1_525 ec64359_4088_1_1031) (ec64359_4088_1_3756 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_4088_1_3754 q p P)) ec64359_4088_1_364 (Nat.mul (nat_lit 2) ec64359_4088_1_296) (ec64359_4088_1_3745 q p P) (ec64359_4088_1_3761 q p P (ec64359_4088_1_3754 q p P) ec64359_4088_1_296
    (nat_lit 2) (ec64359_4088_1_3751 q p P ec64359_4088_1_32 (ec64359_4088_1_3754 q p P) (ec64359_4088_1_1215 q p P) (ec64359_4088_1_2123 q p P))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec64359_4088_1_1833 q p P ec64359_4088_1_525 ec64359_4088_1_1031 Bool.true Bool.true (ec64359_4088_1_3753 q p P (ec64359_4088_1_3744 q p) (ec64359_4088_1_3756 q p P) ec64359_4088_1_332 ec64359_4088_1_364 (ec64359_4088_1_3751 q p P ec64359_4088_1_62 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3765 q p P) (ec64359_4088_1_3760 q p P)) (ec64359_4088_1_3745 q p P) (ec64359_4088_1_3774 q p P h)) (ec64359_4088_1_2220 q p P (ec64359_4088_1_3753 q p P (ec64359_4088_1_3770 q p P) (ec64359_4088_1_3744 q p) ec64359_4088_1_306 ec64359_4088_1_336 (ec64359_4088_1_3761 q p P (ec64359_4088_1_3767 q p P) ec64359_4088_1_234 (nat_lit 2) (ec64359_4088_1_3751 q p P (nat_lit 1) (ec64359_4088_1_3767 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec64359_4088_1_2129 q p P))) (ec64359_4088_1_1822 q p P ec64359_4088_1_62 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3765 q p P) (ec64359_4088_1_3760 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P)) (ec64359_4088_1_450 q p) (ec64359_4088_1_1299 q p P) (ec64359_4088_1_97 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3767 q p P)
    (ec64359_4088_1_3668 q p)) (ec64359_4088_1_2875 q p P (ec64359_4088_1_3650_q846 q p P (ec64359_4088_1_3573_q846 q p P (ec64359_4088_1_3393_q846 q p P (ec64359_4088_1_3038_q846 q p P (ec64359_4088_1_1893 q p P ec64359_4088_1_1626 ec64359_4088_1_1355 Bool.false Bool.false (ec64359_4088_1_3749 q p P ec64359_4088_1_1616 Bool.false (nat_lit 127) (ec64359_4088_1_2232 q p P ((ec64359_4088_1_3762 q p P).2.2.2.2.2.1 h_1))) (ec64359_4088_1_3749 q p P ec64359_4088_1_1345 Bool.false (nat_lit 127) (ec64359_4088_1_2346 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_3759 q p P) (ec64359_4088_1_54 q) hz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_4088_1_3767 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_4088_1_3762 q p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_548 q p) (ec64359_4088_1_2120 q p))) h_1))))))))))))))))))))))))))))))) (ec64359_4088_1_3122 q p P)) (ec64359_4088_1_3594_q846 q p P)) (ec64359_4088_1_3651_q846 q p P)) (ec64359_4088_1_3638_q846 q p P (ec64359_4088_1_3768 q p P ec64359_4088_1_1756 ec64359_4088_1_1778 Bool.true Bool.false (ec64359_4088_1_3768 q p P ec64359_4088_1_1471 ec64359_4088_1_1676 Bool.true Bool.false
    (ec64359_4088_1_3746 q p P ec64359_4088_1_1446 Bool.true (nat_lit 63) (ec64359_4088_1_2787 q p P (ec64359_4088_1_3773 q p P h))) (ec64359_4088_1_3546_q846 q p P (ec64359_4088_1_3746 q p P ec64359_4088_1_1426 Bool.false (nat_lit 63) (ec64359_4088_1_3558 q p P (ec64359_4088_1_3690 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (Nat.add ec64359_4088_1_1052 ec64359_4088_1_606) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3754 q p P) (nat_lit 0) (ec64359_4088_1_218 ec64359_4088_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_3766 q p P ec64359_4088_1_43 (ec64359_4088_1_3754 q p P) (ec64359_4088_1_1212 q p P) (ec64359_4088_1_2124 q p P)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec64359_4088_1_3748 q p P ec64359_4088_1_1052 ec64359_4088_1_606 Bool.true Bool.true (ec64359_4088_1_3748 q p P ec64359_4088_1_530 ec64359_4088_1_608 Bool.true Bool.false (ec64359_4088_1_3769 q p P (ec64359_4088_1_3744 q p) (ec64359_4088_1_3756 q p P) ec64359_4088_1_341 ec64359_4088_1_374 (ec64359_4088_1_3766 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (ec64359_4088_1_3771 q p P ec64359_4088_1_145 (ec64359_4088_1_3756 q p P) (ec64359_4088_1_1696 q p P) (ec64359_4088_1_1827 q p P)) (ec64359_4088_1_3774 q p P h)) (ec64359_4088_1_2213 q p P)) (ec64359_4088_1_3748 q p P ec64359_4088_1_289 ec64359_4088_1_483 Bool.true Bool.true
    (ec64359_4088_1_3769 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3767 q p P) (nat_lit 0) ec64359_4088_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_2132 q p P) h_1) (ec64359_4088_1_3769 q p P (ec64359_4088_1_3770 q p P) (ec64359_4088_1_3744 q p) ec64359_4088_1_294 ec64359_4088_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_3763 q p P) (ec64359_4088_1_3767 q p P) ec64359_4088_1_237 (nat_lit 2) (ec64359_4088_1_3766 q p P (nat_lit 1) (ec64359_4088_1_3767 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec64359_4088_1_2130 q p P))) (ec64359_4088_1_3771 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P)) (ec64359_4088_1_450 q p) (ec64359_4088_1_1299 q p P) (ec64359_4088_1_97 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3767 q p P) (ec64359_4088_1_3668 q p)) (ec64359_4088_1_2875 q p P (ec64359_4088_1_3650_q846 q p P (ec64359_4088_1_3573_q846 q p P (ec64359_4088_1_3393_q846 q p P (ec64359_4088_1_3038_q846 q p P (ec64359_4088_1_1893 q p P ec64359_4088_1_1626 ec64359_4088_1_1355 Bool.false Bool.false (ec64359_4088_1_3749 q p P ec64359_4088_1_1616 Bool.false
    (nat_lit 127) (ec64359_4088_1_2232 q p P ((ec64359_4088_1_3762 q p P).2.2.2.2.2.1 h_1))) (ec64359_4088_1_3749 q p P ec64359_4088_1_1345 Bool.false (nat_lit 127) (ec64359_4088_1_2346 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_3759 q p P) (ec64359_4088_1_54 q) hz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_4088_1_3767 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_4088_1_3762 q p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_548 q p) (ec64359_4088_1_2120 q p))) h_1)))))))))))))))))))))) (ec64359_4088_1_3768 q p P ec64359_4088_1_1570 ec64359_4088_1_1715 Bool.false Bool.false (ec64359_4088_1_3746 q p P ec64359_4088_1_1569 Bool.false (nat_lit 63) (ec64359_4088_1_3487 q p P (ec64359_4088_1_97 (ec64359_4088_1_3756 q p P) (ec64359_4088_1_3754 q p P) (ec64359_4088_1_3720 q p P h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) (Nat.add ec64359_4088_1_525 ec64359_4088_1_1031) (ec64359_4088_1_3756 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_4088_1_3754 q p P)) ec64359_4088_1_364
    (Nat.mul (nat_lit 2) ec64359_4088_1_296) (ec64359_4088_1_3745 q p P) (ec64359_4088_1_3761 q p P (ec64359_4088_1_3754 q p P) ec64359_4088_1_296 (nat_lit 2) (ec64359_4088_1_3751 q p P ec64359_4088_1_32 (ec64359_4088_1_3754 q p P) (ec64359_4088_1_1215 q p P) (ec64359_4088_1_2123 q p P))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec64359_4088_1_1833 q p P ec64359_4088_1_525 ec64359_4088_1_1031 Bool.true Bool.true (ec64359_4088_1_3753 q p P (ec64359_4088_1_3744 q p) (ec64359_4088_1_3756 q p P) ec64359_4088_1_332 ec64359_4088_1_364 (ec64359_4088_1_3751 q p P ec64359_4088_1_62 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3765 q p P) (ec64359_4088_1_3760 q p P)) (ec64359_4088_1_3745 q p P) (ec64359_4088_1_3774 q p P h)) (ec64359_4088_1_2220 q p P (ec64359_4088_1_3753 q p P (ec64359_4088_1_3770 q p P) (ec64359_4088_1_3744 q p) ec64359_4088_1_306 ec64359_4088_1_336 (ec64359_4088_1_3761 q p P (ec64359_4088_1_3767 q p P) ec64359_4088_1_234 (nat_lit 2) (ec64359_4088_1_3751 q p P (nat_lit 1) (ec64359_4088_1_3767 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec64359_4088_1_2129 q p P))) (ec64359_4088_1_1822 q p P ec64359_4088_1_62 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3765 q p P) (ec64359_4088_1_3760 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P))
    (ec64359_4088_1_450 q p) (ec64359_4088_1_1299 q p P) (ec64359_4088_1_97 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3767 q p P) (ec64359_4088_1_3668 q p)) (ec64359_4088_1_2875 q p P (ec64359_4088_1_3650_q846 q p P (ec64359_4088_1_3573_q846 q p P (ec64359_4088_1_3393_q846 q p P (ec64359_4088_1_3038_q846 q p P (ec64359_4088_1_1893 q p P ec64359_4088_1_1626 ec64359_4088_1_1355 Bool.false Bool.false (ec64359_4088_1_3749 q p P ec64359_4088_1_1616 Bool.false (nat_lit 127) (ec64359_4088_1_2232 q p P ((ec64359_4088_1_3762 q p P).2.2.2.2.2.1 h_1))) (ec64359_4088_1_3749 q p P ec64359_4088_1_1345 Bool.false (nat_lit 127) (ec64359_4088_1_2346 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_3759 q p P) (ec64359_4088_1_54 q) hz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_4088_1_3767 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_4088_1_3762 q p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_548 q p) (ec64359_4088_1_2120 q p))) h_1)))))))))))))))))))) (ec64359_4088_1_3768 q p P ec64359_4088_1_1605 ec64359_4088_1_1549 Bool.false Bool.false (ec64359_4088_1_3746 q p P ec64359_4088_1_1599 Bool.false
    (nat_lit 63) (ec64359_4088_1_3429 q p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec64359_4088_1_628 q p) (ec64359_4088_1_593 P)).2.2.2.2.2.2.2.2.2.2.1 (ec64359_4088_1_2898 q p P (ec64359_4088_1_3750 q p P ec64359_4088_1_1957 ec64359_4088_1_2106 Bool.true Bool.true (ec64359_4088_1_3750 q p P ec64359_4088_1_1801 ec64359_4088_1_1877 Bool.true Bool.false (ec64359_4088_1_3750 q p P ec64359_4088_1_1579 ec64359_4088_1_1741 Bool.true Bool.false (ec64359_4088_1_3229 q p P (ec64359_4088_1_3752 q p P ec64359_4088_1_1325 Bool.false (nat_lit 1) (ec64359_4088_1_3313 q p P hy))) (ec64359_4088_1_3590_q846 q p P)) (ec64359_4088_1_3655_q846 q p P)) (ec64359_4088_1_3632_q846 q p P (ec64359_4088_1_3750 q p P ec64359_4088_1_1760 ec64359_4088_1_1769 Bool.true Bool.true (ec64359_4088_1_3207 q p P (ec64359_4088_1_3750 q p P ec64359_4088_1_1487 ec64359_4088_1_1547 Bool.true Bool.false (ec64359_4088_1_3752 q p P ec64359_4088_1_1480 Bool.true (nat_lit 131071) (ec64359_4088_1_2740 q p P (ec64359_4088_1_3773 q p P h))) (ec64359_4088_1_3555_q846 q p P))) (ec64359_4088_1_3750 q p P ec64359_4088_1_1491 ec64359_4088_1_1702 Bool.false Bool.true (ec64359_4088_1_3752 q p P ec64359_4088_1_1484 Bool.false (nat_lit 131071) (ec64359_4088_1_3578 q p P (ec64359_4088_1_3690 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (Nat.add ec64359_4088_1_1052 ec64359_4088_1_606) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec64359_4088_1_3754 q p P) (nat_lit 0) (ec64359_4088_1_218 ec64359_4088_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_3766 q p P ec64359_4088_1_43 (ec64359_4088_1_3754 q p P) (ec64359_4088_1_1212 q p P) (ec64359_4088_1_2124 q p P)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec64359_4088_1_3748 q p P ec64359_4088_1_1052 ec64359_4088_1_606 Bool.true Bool.true (ec64359_4088_1_3748 q p P ec64359_4088_1_530 ec64359_4088_1_608 Bool.true Bool.false (ec64359_4088_1_3769 q p P (ec64359_4088_1_3744 q p) (ec64359_4088_1_3756 q p P) ec64359_4088_1_341 ec64359_4088_1_374 (ec64359_4088_1_3766 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (ec64359_4088_1_3771 q p P ec64359_4088_1_145 (ec64359_4088_1_3756 q p P) (ec64359_4088_1_1696 q p P) (ec64359_4088_1_1827 q p P)) (ec64359_4088_1_3774 q p P h)) (ec64359_4088_1_2213 q p P)) (ec64359_4088_1_3748 q p P ec64359_4088_1_289 ec64359_4088_1_483 Bool.true Bool.true (ec64359_4088_1_3769 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3767 q p P) (nat_lit 0) ec64359_4088_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_2132 q p P) h_1) (ec64359_4088_1_3769 q p P (ec64359_4088_1_3770 q p P) (ec64359_4088_1_3744 q p) ec64359_4088_1_294 ec64359_4088_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_3763 q p P) (ec64359_4088_1_3767 q p P) ec64359_4088_1_237
    (nat_lit 2) (ec64359_4088_1_3766 q p P (nat_lit 1) (ec64359_4088_1_3767 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec64359_4088_1_2130 q p P))) (ec64359_4088_1_3771 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P)) (ec64359_4088_1_450 q p) (ec64359_4088_1_1299 q p P) (ec64359_4088_1_97 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3767 q p P) (ec64359_4088_1_3668 q p)) (ec64359_4088_1_2875 q p P (ec64359_4088_1_3650_q846 q p P (ec64359_4088_1_3573_q846 q p P (ec64359_4088_1_3393_q846 q p P (ec64359_4088_1_3038_q846 q p P (ec64359_4088_1_1893 q p P ec64359_4088_1_1626 ec64359_4088_1_1355 Bool.false Bool.false (ec64359_4088_1_3749 q p P ec64359_4088_1_1616 Bool.false (nat_lit 127) (ec64359_4088_1_2232 q p P ((ec64359_4088_1_3762 q p P).2.2.2.2.2.1 h_1))) (ec64359_4088_1_3749 q p P ec64359_4088_1_1345 Bool.false (nat_lit 127) (ec64359_4088_1_2346 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_3759 q p P) (ec64359_4088_1_54 q) hz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe
    (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_4088_1_3767 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_4088_1_3762 q p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_548 q p) (ec64359_4088_1_2120 q p))) h_1)))))))))))))))))))) (ec64359_4088_1_3750 q p P ec64359_4088_1_1466 ec64359_4088_1_1583 Bool.true Bool.false (ec64359_4088_1_3752 q p P ec64359_4088_1_1442 Bool.true (nat_lit 1) (ec64359_4088_1_3586 q p P (ec64359_4088_1_3703 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3714 q p P) (ec64359_4088_1_3704 q p P (ec64359_4088_1_3701 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (Nat.add ec64359_4088_1_1052 ec64359_4088_1_606) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3754 q p P) (nat_lit 0) (ec64359_4088_1_218 ec64359_4088_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_3766 q p P ec64359_4088_1_43 (ec64359_4088_1_3754 q p P) (ec64359_4088_1_1212 q p P) (ec64359_4088_1_2124 q p P)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec64359_4088_1_3748 q p P ec64359_4088_1_1052 ec64359_4088_1_606 Bool.true Bool.true (ec64359_4088_1_3748 q p P ec64359_4088_1_530 ec64359_4088_1_608 Bool.true Bool.false
    (ec64359_4088_1_3769 q p P (ec64359_4088_1_3744 q p) (ec64359_4088_1_3756 q p P) ec64359_4088_1_341 ec64359_4088_1_374 (ec64359_4088_1_3766 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (ec64359_4088_1_3771 q p P ec64359_4088_1_145 (ec64359_4088_1_3756 q p P) (ec64359_4088_1_1696 q p P) (ec64359_4088_1_1827 q p P)) (ec64359_4088_1_3774 q p P h)) (ec64359_4088_1_2213 q p P)) (ec64359_4088_1_3748 q p P ec64359_4088_1_289 ec64359_4088_1_483 Bool.true Bool.true (ec64359_4088_1_3769 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3767 q p P) (nat_lit 0) ec64359_4088_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_2132 q p P) h_1) (ec64359_4088_1_3769 q p P (ec64359_4088_1_3770 q p P) (ec64359_4088_1_3744 q p) ec64359_4088_1_294 ec64359_4088_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_3763 q p P) (ec64359_4088_1_3767 q p P) ec64359_4088_1_237 (nat_lit 2) (ec64359_4088_1_3766 q p P (nat_lit 1) (ec64359_4088_1_3767 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec64359_4088_1_2130 q p P))) (ec64359_4088_1_3771 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le
    (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P)) (ec64359_4088_1_450 q p) (ec64359_4088_1_1299 q p P) (ec64359_4088_1_97 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3767 q p P) (ec64359_4088_1_3668 q p)) (ec64359_4088_1_2875 q p P (ec64359_4088_1_3650_q846 q p P (ec64359_4088_1_3573_q846 q p P (ec64359_4088_1_3393_q846 q p P (ec64359_4088_1_3038_q846 q p P (ec64359_4088_1_1893 q p P ec64359_4088_1_1626 ec64359_4088_1_1355 Bool.false Bool.false (ec64359_4088_1_3749 q p P ec64359_4088_1_1616 Bool.false (nat_lit 127) (ec64359_4088_1_2232 q p P ((ec64359_4088_1_3762 q p P).2.2.2.2.2.1 h_1))) (ec64359_4088_1_3749 q p P ec64359_4088_1_1345 Bool.false (nat_lit 127) (ec64359_4088_1_2346 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_3759 q p P) (ec64359_4088_1_54 q) hz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_4088_1_3767 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_4088_1_3762 q p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_548 q p) (ec64359_4088_1_2120 q p))) h_1))))))))))))))))))))))) (ec64359_4088_1_3752 q p P ec64359_4088_1_1574 Bool.false
    (nat_lit 131071) (ec64359_4088_1_3489 q p P (ec64359_4088_1_97 (ec64359_4088_1_3756 q p P) (ec64359_4088_1_3754 q p P) (ec64359_4088_1_3720 q p P h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) (Nat.add ec64359_4088_1_525 ec64359_4088_1_1031) (ec64359_4088_1_3756 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_4088_1_3754 q p P)) ec64359_4088_1_364 (Nat.mul (nat_lit 2) ec64359_4088_1_296) (ec64359_4088_1_3745 q p P) (ec64359_4088_1_3761 q p P (ec64359_4088_1_3754 q p P) ec64359_4088_1_296 (nat_lit 2) (ec64359_4088_1_3751 q p P ec64359_4088_1_32 (ec64359_4088_1_3754 q p P) (ec64359_4088_1_1215 q p P) (ec64359_4088_1_2123 q p P))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec64359_4088_1_1833 q p P ec64359_4088_1_525 ec64359_4088_1_1031 Bool.true Bool.true (ec64359_4088_1_3753 q p P (ec64359_4088_1_3744 q p) (ec64359_4088_1_3756 q p P) ec64359_4088_1_332 ec64359_4088_1_364 (ec64359_4088_1_3751 q p P ec64359_4088_1_62 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3765 q p P) (ec64359_4088_1_3760 q p P)) (ec64359_4088_1_3745 q p P) (ec64359_4088_1_3774 q p P h)) (ec64359_4088_1_2220 q p P (ec64359_4088_1_3753 q p P (ec64359_4088_1_3770 q p P) (ec64359_4088_1_3744 q p) ec64359_4088_1_306 ec64359_4088_1_336 (ec64359_4088_1_3761 q p P (ec64359_4088_1_3767 q p P) ec64359_4088_1_234 (nat_lit 2) (ec64359_4088_1_3751 q p P (nat_lit 1) (ec64359_4088_1_3767 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 28)) (ec64359_4088_1_2129 q p P))) (ec64359_4088_1_1822 q p P ec64359_4088_1_62 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3765 q p P) (ec64359_4088_1_3760 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P)) (ec64359_4088_1_450 q p) (ec64359_4088_1_1299 q p P) (ec64359_4088_1_97 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3767 q p P) (ec64359_4088_1_3668 q p)) (ec64359_4088_1_2875 q p P (ec64359_4088_1_3650_q846 q p P (ec64359_4088_1_3573_q846 q p P (ec64359_4088_1_3393_q846 q p P (ec64359_4088_1_3038_q846 q p P (ec64359_4088_1_1893 q p P ec64359_4088_1_1626 ec64359_4088_1_1355 Bool.false Bool.false (ec64359_4088_1_3749 q p P ec64359_4088_1_1616 Bool.false (nat_lit 127) (ec64359_4088_1_2232 q p P ((ec64359_4088_1_3762 q p P).2.2.2.2.2.1 h_1))) (ec64359_4088_1_3749 q p P ec64359_4088_1_1345 Bool.false (nat_lit 127) (ec64359_4088_1_2346 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_3759 q p P) (ec64359_4088_1_54 q) hz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero)
    (ec64359_4088_1_3767 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_4088_1_3762 q p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_548 q p) (ec64359_4088_1_2120 q p))) h_1))))))))))))))))))))))))))))) (ec64359_4088_1_3746 q p P ec64359_4088_1_1531 Bool.false (nat_lit 63) (ec64359_4088_1_3504 q p P (ec64359_4088_1_3713 q p P (ec64359_4088_1_3704 q p P (ec64359_4088_1_3701 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (Nat.add ec64359_4088_1_1052 ec64359_4088_1_606) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3754 q p P) (nat_lit 0) (ec64359_4088_1_218 ec64359_4088_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_3766 q p P ec64359_4088_1_43 (ec64359_4088_1_3754 q p P) (ec64359_4088_1_1212 q p P) (ec64359_4088_1_2124 q p P)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec64359_4088_1_3748 q p P ec64359_4088_1_1052 ec64359_4088_1_606 Bool.true Bool.true (ec64359_4088_1_3748 q p P ec64359_4088_1_530 ec64359_4088_1_608 Bool.true Bool.false (ec64359_4088_1_3769 q p P (ec64359_4088_1_3744 q p) (ec64359_4088_1_3756 q p P) ec64359_4088_1_341 ec64359_4088_1_374 (ec64359_4088_1_3766 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (ec64359_4088_1_3771 q p P ec64359_4088_1_145
    (ec64359_4088_1_3756 q p P) (ec64359_4088_1_1696 q p P) (ec64359_4088_1_1827 q p P)) (ec64359_4088_1_3774 q p P h)) (ec64359_4088_1_2213 q p P)) (ec64359_4088_1_3748 q p P ec64359_4088_1_289 ec64359_4088_1_483 Bool.true Bool.true (ec64359_4088_1_3769 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3767 q p P) (nat_lit 0) ec64359_4088_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_2132 q p P) h_1) (ec64359_4088_1_3769 q p P (ec64359_4088_1_3770 q p P) (ec64359_4088_1_3744 q p) ec64359_4088_1_294 ec64359_4088_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_3763 q p P) (ec64359_4088_1_3767 q p P) ec64359_4088_1_237 (nat_lit 2) (ec64359_4088_1_3766 q p P (nat_lit 1) (ec64359_4088_1_3767 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec64359_4088_1_2130 q p P))) (ec64359_4088_1_3771 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P)) (ec64359_4088_1_450 q p) (ec64359_4088_1_1299 q p P) (ec64359_4088_1_97 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3767 q p P) (ec64359_4088_1_3668 q p)) (ec64359_4088_1_2875 q p P (ec64359_4088_1_3650_q846 q p P
    (ec64359_4088_1_3573_q846 q p P (ec64359_4088_1_3393_q846 q p P (ec64359_4088_1_3038_q846 q p P (ec64359_4088_1_1893 q p P ec64359_4088_1_1626 ec64359_4088_1_1355 Bool.false Bool.false (ec64359_4088_1_3749 q p P ec64359_4088_1_1616 Bool.false (nat_lit 127) (ec64359_4088_1_2232 q p P ((ec64359_4088_1_3762 q p P).2.2.2.2.2.1 h_1))) (ec64359_4088_1_3749 q p P ec64359_4088_1_1345 Bool.false (nat_lit 127) (ec64359_4088_1_2346 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_3759 q p P) (ec64359_4088_1_54 q) hz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_4088_1_3767 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_4088_1_3762 q p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_548 q p) (ec64359_4088_1_2120 q p))) h_1))))))))))))))))))) (ec64359_4088_1_3451 q p P (ec64359_4088_1_3755 q p P ec64359_4088_1_1956 ec64359_4088_1_2105 Bool.true Bool.true (ec64359_4088_1_3755 q p P ec64359_4088_1_1800 ec64359_4088_1_1876 Bool.true Bool.false (ec64359_4088_1_3755 q p P ec64359_4088_1_1581 ec64359_4088_1_1739 Bool.true Bool.false (ec64359_4088_1_3228 q p P (ec64359_4088_1_3757 q p P ec64359_4088_1_1324 Bool.false
    (nat_lit 3) (ec64359_4088_1_3311 q p P hy))) (ec64359_4088_1_3589_q846 q p P)) (ec64359_4088_1_3657_q846 q p P)) (ec64359_4088_1_3634_q846 q p P (ec64359_4088_1_3755 q p P ec64359_4088_1_1758 ec64359_4088_1_1766 Bool.true Bool.true (ec64359_4088_1_3205 q p P (ec64359_4088_1_3755 q p P ec64359_4088_1_1494 ec64359_4088_1_1546 Bool.true Bool.false (ec64359_4088_1_3757 q p P ec64359_4088_1_1481 Bool.true (nat_lit 65535) (ec64359_4088_1_2736 q p P (ec64359_4088_1_3773 q p P h))) (ec64359_4088_1_3554_q846 q p P))) (ec64359_4088_1_3755 q p P ec64359_4088_1_1489 ec64359_4088_1_1700 Bool.false Bool.true (ec64359_4088_1_3757 q p P ec64359_4088_1_1482 Bool.false (nat_lit 65535) (ec64359_4088_1_3576 q p P (ec64359_4088_1_3690 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (Nat.add ec64359_4088_1_1052 ec64359_4088_1_606) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3754 q p P) (nat_lit 0) (ec64359_4088_1_218 ec64359_4088_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_3766 q p P ec64359_4088_1_43 (ec64359_4088_1_3754 q p P) (ec64359_4088_1_1212 q p P) (ec64359_4088_1_2124 q p P)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec64359_4088_1_3748 q p P ec64359_4088_1_1052 ec64359_4088_1_606 Bool.true Bool.true (ec64359_4088_1_3748 q p P ec64359_4088_1_530 ec64359_4088_1_608 Bool.true Bool.false (ec64359_4088_1_3769 q p P (ec64359_4088_1_3744 q p)
    (ec64359_4088_1_3756 q p P) ec64359_4088_1_341 ec64359_4088_1_374 (ec64359_4088_1_3766 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (ec64359_4088_1_3771 q p P ec64359_4088_1_145 (ec64359_4088_1_3756 q p P) (ec64359_4088_1_1696 q p P) (ec64359_4088_1_1827 q p P)) (ec64359_4088_1_3774 q p P h)) (ec64359_4088_1_2213 q p P)) (ec64359_4088_1_3748 q p P ec64359_4088_1_289 ec64359_4088_1_483 Bool.true Bool.true (ec64359_4088_1_3769 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3767 q p P) (nat_lit 0) ec64359_4088_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_2132 q p P) h_1) (ec64359_4088_1_3769 q p P (ec64359_4088_1_3770 q p P) (ec64359_4088_1_3744 q p) ec64359_4088_1_294 ec64359_4088_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_3763 q p P) (ec64359_4088_1_3767 q p P) ec64359_4088_1_237 (nat_lit 2) (ec64359_4088_1_3766 q p P (nat_lit 1) (ec64359_4088_1_3767 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec64359_4088_1_2130 q p P))) (ec64359_4088_1_3771 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3744 q p)
    (ec64359_4088_1_3770 q p P)) (ec64359_4088_1_450 q p) (ec64359_4088_1_1299 q p P) (ec64359_4088_1_97 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3767 q p P) (ec64359_4088_1_3668 q p)) (ec64359_4088_1_2875 q p P (ec64359_4088_1_3650_q846 q p P (ec64359_4088_1_3573_q846 q p P (ec64359_4088_1_3393_q846 q p P (ec64359_4088_1_3038_q846 q p P (ec64359_4088_1_1893 q p P ec64359_4088_1_1626 ec64359_4088_1_1355 Bool.false Bool.false (ec64359_4088_1_3749 q p P ec64359_4088_1_1616 Bool.false (nat_lit 127) (ec64359_4088_1_2232 q p P ((ec64359_4088_1_3762 q p P).2.2.2.2.2.1 h_1))) (ec64359_4088_1_3749 q p P ec64359_4088_1_1345 Bool.false (nat_lit 127) (ec64359_4088_1_2346 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_3759 q p P) (ec64359_4088_1_54 q) hz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_4088_1_3767 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_4088_1_3762 q p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_548 q p) (ec64359_4088_1_2120 q p))) h_1)))))))))))))))))))) (ec64359_4088_1_3755 q p P ec64359_4088_1_1445 ec64359_4088_1_1582 Bool.true Bool.false
    (ec64359_4088_1_3582 q p P (ec64359_4088_1_3703 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3714 q p P) (ec64359_4088_1_3704 q p P (ec64359_4088_1_3701 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec64359_4088_1_209 (ec64359_4088_1_1819 q p P) (Nat.add ec64359_4088_1_1052 ec64359_4088_1_606) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_3754 q p P) (nat_lit 0) (ec64359_4088_1_218 ec64359_4088_1_43) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_3766 q p P ec64359_4088_1_43 (ec64359_4088_1_3754 q p P) (ec64359_4088_1_1212 q p P) (ec64359_4088_1_2124 q p P)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec64359_4088_1_3748 q p P ec64359_4088_1_1052 ec64359_4088_1_606 Bool.true Bool.true (ec64359_4088_1_3748 q p P ec64359_4088_1_530 ec64359_4088_1_608 Bool.true Bool.false (ec64359_4088_1_3769 q p P (ec64359_4088_1_3744 q p) (ec64359_4088_1_3756 q p P) ec64359_4088_1_341 ec64359_4088_1_374 (ec64359_4088_1_3766 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (ec64359_4088_1_3771 q p P ec64359_4088_1_145 (ec64359_4088_1_3756 q p P) (ec64359_4088_1_1696 q p P) (ec64359_4088_1_1827 q p P)) (ec64359_4088_1_3774 q p P h)) (ec64359_4088_1_2213 q p P)) (ec64359_4088_1_3748 q p P ec64359_4088_1_289 ec64359_4088_1_483 Bool.true Bool.true (ec64359_4088_1_3769 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero
    (ec64359_4088_1_3767 q p P) (nat_lit 0) ec64359_4088_1_274 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec64359_4088_1_3763 q p P)) (ec64359_4088_1_2132 q p P) h_1) (ec64359_4088_1_3769 q p P (ec64359_4088_1_3770 q p P) (ec64359_4088_1_3744 q p) ec64359_4088_1_294 ec64359_4088_1_337 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_3763 q p P) (ec64359_4088_1_3767 q p P) ec64359_4088_1_237 (nat_lit 2) (ec64359_4088_1_3766 q p P (nat_lit 1) (ec64359_4088_1_3767 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec64359_4088_1_2130 q p P))) (ec64359_4088_1_3771 q p P ec64359_4088_1_88 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3764 q p P) (ec64359_4088_1_3758 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P)) (ec64359_4088_1_450 q p) (ec64359_4088_1_1299 q p P) (ec64359_4088_1_97 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3767 q p P) (ec64359_4088_1_3668 q p)) (ec64359_4088_1_2875 q p P (ec64359_4088_1_3650_q846 q p P (ec64359_4088_1_3573_q846 q p P (ec64359_4088_1_3393_q846 q p P (ec64359_4088_1_3038_q846 q p P (ec64359_4088_1_1893 q p P ec64359_4088_1_1626 ec64359_4088_1_1355 Bool.false Bool.false (ec64359_4088_1_3749 q p P ec64359_4088_1_1616 Bool.false (nat_lit 127) (ec64359_4088_1_2232 q p P ((ec64359_4088_1_3762 q p P).2.2.2.2.2.1 h_1)))
    (ec64359_4088_1_3749 q p P ec64359_4088_1_1345 Bool.false (nat_lit 127) (ec64359_4088_1_2346 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_3759 q p P) (ec64359_4088_1_54 q) hz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_4088_1_3767 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_4088_1_3762 q p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_548 q p) (ec64359_4088_1_2120 q p))) h_1)))))))))))))))))))))) (ec64359_4088_1_3757 q p P ec64359_4088_1_1576 Bool.false (nat_lit 65535) (ec64359_4088_1_3490 q p P (ec64359_4088_1_97 (ec64359_4088_1_3756 q p P) (ec64359_4088_1_3754 q p P) (ec64359_4088_1_3720 q p P h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec64359_4088_1_194 (ec64359_4088_1_1818 q p P) (Nat.add ec64359_4088_1_525 ec64359_4088_1_1031) (ec64359_4088_1_3756 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec64359_4088_1_3754 q p P)) ec64359_4088_1_364 (Nat.mul (nat_lit 2) ec64359_4088_1_296) (ec64359_4088_1_3745 q p P) (ec64359_4088_1_3761 q p P (ec64359_4088_1_3754 q p P) ec64359_4088_1_296
    (nat_lit 2) (ec64359_4088_1_3751 q p P ec64359_4088_1_32 (ec64359_4088_1_3754 q p P) (ec64359_4088_1_1215 q p P) (ec64359_4088_1_2123 q p P))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec64359_4088_1_1833 q p P ec64359_4088_1_525 ec64359_4088_1_1031 Bool.true Bool.true (ec64359_4088_1_3753 q p P (ec64359_4088_1_3744 q p) (ec64359_4088_1_3756 q p P) ec64359_4088_1_332 ec64359_4088_1_364 (ec64359_4088_1_3751 q p P ec64359_4088_1_62 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3765 q p P) (ec64359_4088_1_3760 q p P)) (ec64359_4088_1_3745 q p P) (ec64359_4088_1_3774 q p P h)) (ec64359_4088_1_2220 q p P (ec64359_4088_1_3753 q p P (ec64359_4088_1_3770 q p P) (ec64359_4088_1_3744 q p) ec64359_4088_1_306 ec64359_4088_1_336 (ec64359_4088_1_3761 q p P (ec64359_4088_1_3767 q p P) ec64359_4088_1_234 (nat_lit 2) (ec64359_4088_1_3751 q p P (nat_lit 1) (ec64359_4088_1_3767 q p P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec64359_4088_1_2129 q p P))) (ec64359_4088_1_1822 q p P ec64359_4088_1_62 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3765 q p P) (ec64359_4088_1_3760 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3744 q p) (ec64359_4088_1_3770 q p P)) (ec64359_4088_1_450 q p) (ec64359_4088_1_1299 q p P) (ec64359_4088_1_97 (ec64359_4088_1_3744 q p) (ec64359_4088_1_3767 q p P)
    (ec64359_4088_1_3668 q p)) (ec64359_4088_1_2875 q p P (ec64359_4088_1_3650_q846 q p P (ec64359_4088_1_3573_q846 q p P (ec64359_4088_1_3393_q846 q p P (ec64359_4088_1_3038_q846 q p P (ec64359_4088_1_1893 q p P ec64359_4088_1_1626 ec64359_4088_1_1355 Bool.false Bool.false (ec64359_4088_1_3749 q p P ec64359_4088_1_1616 Bool.false (nat_lit 127) (ec64359_4088_1_2232 q p P ((ec64359_4088_1_3762 q p P).2.2.2.2.2.1 h_1))) (ec64359_4088_1_3749 q p P ec64359_4088_1_1345 Bool.false (nat_lit 127) (ec64359_4088_1_2346 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec64359_4088_1_3759 q p P) (ec64359_4088_1_54 q) hz (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec64359_4088_1_3759 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec64359_4088_1_3767 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec64359_4088_1_3762 q p P).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_548 q p) (ec64359_4088_1_2120 q p))) h_1)))))))))))))))))))))))))))))))))) (@Eq.refl Bool Bool.true))
  unfold goal
  linear_combination hsum

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.goal_bound_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.goal_bound_q846_oai
